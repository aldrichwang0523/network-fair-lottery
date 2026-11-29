import Lean

/- Lean 4.8.0. Values are nonnegative integer units. A profile uses its own
   utility unit for each agent. Both states of a coin have probability 1/2. -/
namespace FairForest
structure Market (I X : Type) where
  view : X → I → I → Nat
  item : X → I → I → Nat → Prop

namespace Market
variable {I X : Type} (M : Market I X)
def EFcoin (x y : X) := ∀ i j, M.view x i j + M.view y i j ≤ M.view x i i + M.view y i i
def EFX (x : X) := ∀ i j w, M.item x i j w → 0 < w → M.view x i j ≤ M.view x i i + w
def PO (x : X) := ∀ z, (∀ i, M.view x i i ≤ M.view z i i) → ∀ i, M.view z i i ≤ M.view x i i
def GoodCoin (x y : X) := M.EFcoin x y ∧ M.EFX x ∧ M.EFX y ∧ M.PO x ∧ M.PO y
end Market

abbrev Items := List (Bool → Nat)
def Plan : Items → Type
  | [] => Unit
  | _ :: gs => Bool × Plan gs

def view : (gs : Items) → Plan gs → Bool → Bool → Nat
  | [], _, _, _ => 0
  | g :: gs, a, i, j => (if a.1 = j then g i else 0) + view gs a.2 i j

def item : (gs : Items) → Plan gs → Bool → Bool → Nat → Prop
  | [], _, _, _, _ => False
  | g :: gs, a, i, j, w => (a.1 = j ∧ g i = w) ∨ item gs a.2 i j w

def edge (gs : Items) : Market Bool (Plan gs) := ⟨view gs, item gs⟩

def total : Items → Bool → Nat
  | [], _ => 0
  | g :: gs, i => g i + total gs i

theorem conserve (gs) (a : Plan gs) (i j : Bool) :
    view gs a i j + view gs a i (!j) = total gs i := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h := ih a.2
    cases hj : a.1 <;> cases j <;> simp [view, total, hj] at * <;> omega

def flip : (gs : Items) → Plan gs → Plan gs
  | [], _ => ()
  | _ :: gs, a => (!a.1, flip gs a.2)

theorem flip_view (gs) (a : Plan gs) (i j : Bool) :
    view gs (flip gs a) i j = view gs a i (!j) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases hj : a.1 <;> cases j <;> simp [view, flip, hj, ih]

theorem move_one (gs) (a : Plan gs) (i j : Bool) (w)
    (h : item gs a i j w) :
    ∃ b : Plan gs, view gs b i j + w = view gs a i j := by
  induction gs with
  | nil => exact False.elim h
  | cons g gs ih =>
    rcases h with ⟨hj,hw⟩ | ht
    · refine ⟨(!j, a.2), ?_⟩
      cases j <;> simp [view, hj, hw] <;> omega
    · obtain ⟨b,hb⟩ := ih a.2 ht
      exact ⟨(a.1,b), by simp only [view]; omega⟩

def blank : (gs : Items) → Plan gs
  | [] => ()
  | _ :: gs => (false, blank gs)

theorem attained {P : Nat → Prop} (n) (ex : ∃ t, t ≤ n ∧ P t) :
    ∃ t, P t ∧ ∀ s, s ≤ n → P s → s ≤ t := by
  induction n with
  | zero =>
    obtain ⟨t,ht,h⟩ := ex
    exact ⟨t,h,by intros; omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,by intros; assumption⟩
    · obtain ⟨t,ht,hp⟩ := ex
      have hn : t ≠ n+1 := fun e => h (e ▸ hp)
      obtain ⟨b,hb,hm⟩ := ih ⟨t,by omega,hp⟩
      refine ⟨b,hb,?_⟩
      intro s hs hps
      have hn' : s ≠ n+1 := fun e => h (e ▸ hps)
      exact hm s (by omega) hps

def safe (gs) (a : Plan gs) (i : Bool) := view gs a i (!i) ≤ view gs a i i

structure Extremal (gs) (a : Plan gs) (i : Bool) : Prop where
  safeSelf : safe gs a i
  first : ∀ b, safe gs b i → view gs b (!i) (!i) ≤ view gs a (!i) (!i)
  tie : ∀ b, safe gs b i → view gs b (!i) (!i) = view gs a (!i) (!i) →
    view gs b i i ≤ view gs a i i

theorem viewBound (gs) (a : Plan gs) (i j) : view gs a i j ≤ total gs i := by
  have := conserve gs a i j
  omega

theorem safe_either (gs) (a : Plan gs) (i) : safe gs a i ∨ safe gs (flip gs a) i := by
  simp only [safe, flip_view, Bool.not_not]
  omega

theorem extremal_exists (gs) (i : Bool) : ∃ a, Extremal gs a i := by
  have seed : ∃ a, safe gs a i := by
    rcases safe_either gs (blank gs) i with h | h <;> exact ⟨_,h⟩
  obtain ⟨z,hz⟩ := seed
  let P := fun t => ∃ a : Plan gs, safe gs a i ∧ view gs a (!i) (!i) = t
  obtain ⟨v,⟨a,ha,va⟩,hm⟩ := attained (P:=P) (total gs (!i))
    ⟨_,viewBound gs z _ _,z,hz,rfl⟩
  let Q := fun t => ∃ a : Plan gs, safe gs a i ∧ view gs a (!i) (!i) = v ∧ view gs a i i = t
  obtain ⟨u,⟨b,hb,vb,ub⟩,hn⟩ := attained (P:=Q) (total gs i)
    ⟨_,viewBound gs a _ _,a,ha,va,rfl⟩
  refine ⟨b,hb,?_,?_⟩
  · intro c hc
    rw [vb]
    exact hm _ (viewBound gs c _ _) ⟨c,hc,rfl⟩
  · intro c hc eq
    rw [ub]
    exact hn _ (viewBound gs c _ _) ⟨c,hc,eq.trans vb,rfl⟩

theorem extremal_po (gs) (a : Plan gs) (i) (h : Extremal gs a i) : (edge gs).PO a := by
  intro b hb
  change ∀ j, view gs b j j ≤ view gs a j j
  change ∀ j, view gs a j j ≤ view gs b j j at hb
  have hs := h.safeSelf
  unfold safe at hs
  have ca := conserve gs a i i
  have cb := conserve gs b i i
  have hb' := hb i
  have sb : safe gs b i := by unfold safe; omega
  have ho := h.first b sb
  have eq := Nat.le_antisymm ho (hb (!i))
  have hi := h.tie b sb eq
  intro j
  cases i <;> cases j <;> first | exact hi | exact ho

theorem extremal_efx (gs) (a : Plan gs) (i) (h : Extremal gs a i) : (edge gs).EFX a := by
  have main : ∀ w, item gs a (!i) i w → 0 < w →
      view gs a (!i) i ≤ view gs a (!i) (!i) + w := by
    intro w hw pos
    obtain ⟨b,eq⟩ := move_one gs a (!i) i w hw
    have ca := conserve gs a (!i) i
    have cb := conserve gs b (!i) i
    rcases safe_either gs b i with hs | hs
    · have ho := h.first b hs
      omega
    · have ho := h.first (flip gs b) hs
      simp only [flip_view, Bool.not_not] at ho
      omega
  intro j l w hw pos
  change view gs a j l ≤ view gs a j j + w
  change item gs a j l w at hw
  have hs := h.safeSelf
  unfold safe at hs
  cases i <;> cases j <;> cases l <;> simp at * <;> first | exact main w hw pos | omega

theorem paired_expected (gs) (a b : Plan gs) (i)
    (ha : Extremal gs a i) (hb : Extremal gs b (!i)) :
    view gs a i (!i) + view gs b i (!i) ≤ view gs a i i + view gs b i i := by
  have s := ha.safeSelf
  unfold safe at s
  have ca := conserve gs a i i
  have cb := conserve gs b i i
  rcases safe_either gs a (!i) with h | h
  · have t := hb.first a h
    simp only [Bool.not_not] at t
    omega
  · have t := hb.first (flip gs a) h
    simp only [Bool.not_not,flip_view] at t
    omega

theorem two_person (gs : Items) : ∃ a b, (edge gs).GoodCoin a b := by
  obtain ⟨a,ha⟩ := extremal_exists gs false
  obtain ⟨b,hb⟩ := extremal_exists gs true
  refine ⟨a,b,?_,extremal_efx gs a _ ha,extremal_efx gs b _ hb,
    extremal_po gs a _ ha,extremal_po gs b _ hb⟩
  have hl := paired_expected gs a b false ha hb
  have hr := paired_expected gs b a true hb ha
  intro i j
  change view gs a i j + view gs b i j ≤ view gs a i i + view gs b i i
  cases i <;> cases j <;> simp at * <;> omega


/- The new agent is none. Parent p is the only old agent with a stake in
   the new goods; true is the parent's side, false the leaf's side. -/
def bridgeRole {I : Type} [DecidableEq I] (p : I) : Option I → Option Bool
  | none => some false
  | some i => if i = p then some true else none

def liftV {I : Type} (f : I → I → Nat) : Option I → Option I → Nat
  | some i, some j => f i j
  | _, _ => 0

def liftP {I : Type} (f : I → I → Nat → Prop) : Option I → Option I → Nat → Prop
  | some i, some j, w => f i j w
  | _, _, _ => False

def attach {I X Y : Type} [DecidableEq I] (M : Market I X) (B : Market Bool Y)
    (p : I) : Market (Option I) (X × Y) where
  view a i j := liftV (M.view a.1) i j +
    liftV (B.view a.2) (bridgeRole p i) (bridgeRole p j)
  item a i j w := liftP (M.item a.1) i j w ∨
    liftP (B.item a.2) (bridgeRole p i) (bridgeRole p j) w

theorem attach_expected {I X Y : Type} [DecidableEq I] (M : Market I X) (B : Market Bool Y)
    (p : I) {a b : X} {c d : Y} (h : M.EFcoin a b) (k : B.EFcoin c d) :
    (attach M B p).EFcoin (a,c) (b,d) := by
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact Nat.le_refl _
    | some j =>
      by_cases hj : j = p <;> simp [attach,bridgeRole,liftV,hj]
      exact k false true
  | some i =>
    cases j with
    | none =>
      by_cases hi : i = p <;> simp [attach,bridgeRole,liftV,hi]
      have := k true false
      omega
    | some j =>
      have old := h i j
      by_cases hi : i = p <;> by_cases hj : j = p <;>
        simp [attach,bridgeRole,liftV,hi,hj] at * <;> omega

theorem attach_efx {I X Y : Type} [DecidableEq I] (M : Market I X) (B : Market Bool Y)
    (p : I) {a : X} {c : Y} (h : M.EFX a) (k : B.EFX c) :
    (attach M B p).EFX (a,c) := by
  intro i j w hw pos
  cases i with
  | none =>
    cases j with
    | none => omega
    | some j =>
      by_cases hj : j = p <;> simp [attach,bridgeRole,liftV,liftP,hj] at *
      exact k false true w hw pos
  | some i =>
    cases j with
    | none =>
      by_cases hi : i = p <;> simp [attach,bridgeRole,liftV,liftP,hi] at *
      have := k true false w hw pos
      omega
    | some j =>
      by_cases hi : i = p <;> by_cases hj : j = p <;>
        simp [attach,bridgeRole,liftV,liftP,hi,hj] at *
      all_goals first | omega | have := h _ _ _ hw pos; omega

theorem attach_po {I X Y : Type} [DecidableEq I] (M : Market I X) (B : Market Bool Y)
    (p : I) {a : X} {c : Y} (oldPO : M.PO a) (newPO : B.PO c) :
    (attach M B p).PO (a,c) := by
  intro z hz
  obtain ⟨u,v⟩ := z
  have leaf := hz none
  have shared := hz (some p)
  simp [attach,liftV,bridgeRole] at leaf shared
  have elsewhere : ∀ i, i ≠ p → M.view a i i ≤ M.view u i i := by
    intro i hi
    simpa [attach,liftV,bridgeRole,hi] using hz (some i)
  have leftCap : M.view u p p ≤ M.view a p p := by
    by_cases hp : M.view a p p ≤ M.view u p p
    · apply oldPO u _ p
      intro i
      by_cases e : i = p
      · simpa [e] using hp
      · exact elsewhere i e
    · omega
  have rightCap : B.view v true true ≤ B.view c true true := by
    by_cases hp : B.view c true true ≤ B.view v true true
    · apply newPO v _ true
      intro i
      cases i <;> assumption
    · omega
  have oldAll : ∀ i, M.view a i i ≤ M.view u i i := by
    intro i
    by_cases hi : i = p
    · subst i; omega
    · exact elsewhere i hi
  have newAll : ∀ i, B.view c i i ≤ B.view v i i := by
    intro i
    cases i <;> omega
  intro i
  cases i with
  | none => simpa [attach,liftV,bridgeRole] using newPO v newAll false
  | some i =>
    have cap := oldPO u oldAll i
    by_cases hi : i = p <;> simp [attach,liftV,bridgeRole,hi] at * <;> omega

theorem glue_coin {I X Y : Type} [DecidableEq I] (M : Market I X) (B : Market Bool Y)
    (p : I) {a b : X} {c d : Y} (h : M.GoodCoin a b) (k : B.GoodCoin c d) :
    (attach M B p).GoodCoin (a,c) (b,d) := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  rcases k with ⟨k1,k2,k3,k4,k5⟩
  exact ⟨attach_expected M B p h1 k1,attach_efx M B p h2 k2,attach_efx M B p h3 k3,
    attach_po M B p h4 k4,attach_po M B p h5 k5⟩

def Vertex : Nat → Type
  | 0 => Unit
  | n+1 => Option (Vertex n)

instance vertexEq (n) : DecidableEq (Vertex n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Option (Vertex n)))

inductive Tree : Nat → Type where
  | root : Tree 0
  | branch {n} (old : Tree n) (parent : Vertex n) (goods : Items) : Tree (n+1)

def Choice : {n : Nat} → Tree n → Type
  | _, .root => Unit
  | _, .branch t _ gs => Choice t × Plan gs

def market : {n : Nat} → (t : Tree n) → Market (Vertex n) (Choice t)
  | _, .root => ⟨fun _ _ _ => 0,fun _ _ _ _ => False⟩
  | _, .branch t p gs => attach (market t) (edge gs) p

theorem forest_coin {n} (t : Tree n) : ∃ a b, (market t).GoodCoin a b := by
  induction t with
  | root => exact ⟨(),(),(fun _ _ => Nat.le_refl _),(fun _ _ _ h _ => h.elim),(fun _ _ _ h _ => h.elim),
      (fun _ _ _ => Nat.le_refl _),(fun _ _ _ => Nat.le_refl _)⟩
  | branch t p gs ih =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,k⟩ := two_person gs
    exact ⟨(a,c),(b,d),glue_coin _ _ p h k⟩


/- An unrestricted challenger names a recipient for every individual good.
   During recursion, loc maps global names into the current component. -/
def Recipients (R : Type) : Items → Type
  | [] => Unit
  | _ :: gs => R × Recipients R gs

def localPlan {R : Type} : (gs : Items) → Recipients R gs → (R → Option Bool) → Plan gs
  | [], _, _ => ()
  | _ :: gs, a, f => ((f a.1).getD false, localPlan gs a.2 f)

def actualEdge {R : Type} : (gs : Items) → Recipients R gs → (R → Option Bool) → Bool → Nat
  | [], _, _, _ => 0
  | g :: gs, a, f, i => (if f a.1 = some i then g i else 0) + actualEdge gs a.2 f i

theorem repair_edge {R : Type} (gs) (a : Recipients R gs) (f) (i) :
    actualEdge gs a f i ≤ view gs (localPlan gs a f) i i := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have h := ih a.2
    cases eq : f a.1 with
    | none => cases i <;> simp [actualEdge,localPlan,view,eq] <;> omega
    | some j => cases i <;> cases j <;> simp [actualEdge,localPlan,view,eq] <;> omega

def Raw (R : Type) : {n : Nat} → Tree n → Type
  | _, .root => Unit
  | _, .branch t _ gs => Raw R t × Recipients R gs

def oldLoc {I : Type} : Option (Option I) → Option I
  | some (some i) => some i
  | _ => none

def diag {I : Type} (v : I → Nat) : Option I → Nat
  | some i => v i
  | none => 0

def rawOwn {R : Type} : {n : Nat} → (t : Tree n) → Raw R t →
    (R → Option (Vertex n)) → Vertex n → Nat
  | _, .root, _, _, _ => 0
  | _, .branch t p gs, z, f, i =>
    diag (rawOwn t z.1 (fun r => oldLoc (f r))) i +
    diag (actualEdge gs z.2 (fun r => (f r).bind (bridgeRole p))) (bridgeRole p i)

def repair {R : Type} : {n : Nat} → (t : Tree n) → Raw R t →
    (R → Option (Vertex n)) → Choice t
  | _, .root, _, _ => ()
  | _, .branch t p gs, z, f =>
    (repair t z.1 (fun r => oldLoc (f r)),
     localPlan gs z.2 (fun r => (f r).bind (bridgeRole p)))

theorem repair_dominates {R : Type} {n} (t : Tree n) (z : Raw R t) (f) (i) :
    rawOwn t z f i ≤ (market t).view (repair t z f) i i := by
  induction t with
  | root => exact Nat.le_refl _
  | branch t p gs ih =>
    let fo := fun r => oldLoc (f r)
    let fe := fun r => (f r).bind (bridgeRole p)
    have hb := repair_edge gs z.2 fe
    cases i with
    | none => simpa [rawOwn,repair,market,attach,bridgeRole,diag,liftV,edge,fe] using hb false
    | some i =>
      have ho := ih z.1 fo i
      by_cases hi : i = p
      · subst i
        simpa [rawOwn,repair,market,attach,bridgeRole,diag,liftV,edge,fe,fo]
          using Nat.add_le_add ho (hb true)
      · simpa [rawOwn,repair,market,attach,bridgeRole,diag,liftV,edge,hi,fo] using ho

def FullPO {n} (t : Tree n) (a : Choice t) :=
  ∀ z : Raw (Vertex n) t, (∀ i, (market t).view a i i ≤ rawOwn t z some i) →
    ∀ i, rawOwn t z some i ≤ (market t).view a i i

theorem unrestricted {n} (t : Tree n) (a : Choice t) (h : (market t).PO a) : FullPO t a := by
  intro z hz i
  have rep := repair_dominates t z some
  exact Nat.le_trans (rep i) (h (repair t z some) (fun j => Nat.le_trans (hz j) (rep j)) i)

theorem forest_full {n} (t : Tree n) :
    ∃ a b, (market t).EFcoin a b ∧ (market t).EFX a ∧ (market t).EFX b ∧ FullPO t a ∧ FullPO t b := by
  obtain ⟨a,b,ef,ea,eb,pa,pb⟩ := forest_coin t
  exact ⟨a,b,ef,ea,eb,unrestricted t a pa,unrestricted t b pb⟩


/- In fact each agent receives in expectation at least half of the value
   they assign to ALL goods. The factor 1/2 does not depend on population. -/
def stake : {n : Nat} → (t : Tree n) → Vertex n → Nat
  | _, .root, _ => 0
  | _, .branch t p gs, i => diag (stake t) i + diag (total gs) (bridgeRole p i)

theorem edge_half (gs) {a b : Plan gs} (h : (edge gs).EFcoin a b) (i) :
    total gs i ≤ view gs a i i + view gs b i i := by
  have q := h i (!i)
  change view gs a i (!i) + view gs b i (!i) ≤ view gs a i i + view gs b i i at q
  have := conserve gs a i i
  have := conserve gs b i i
  omega

theorem forest_half {n} (t : Tree n) : ∃ a b, (market t).GoodCoin a b ∧
    ∀ i, stake t i ≤ (market t).view a i i + (market t).view b i i := by
  induction t with
  | root =>
    obtain ⟨a,b,h⟩ := forest_coin Tree.root
    exact ⟨a,b,h,fun _ => Nat.le_refl _⟩
  | branch t p gs ih =>
    obtain ⟨a,b,h,half⟩ := ih
    obtain ⟨c,d,k⟩ := two_person gs
    refine ⟨(a,c),(b,d),glue_coin _ _ p h k,?_⟩
    have cap := edge_half gs k.1
    intro ix
    cases ix with
    | none => simpa [stake,market,attach,edge,liftV,diag,bridgeRole] using cap false
    | some i =>
      have ho := half i
      by_cases hi : i = p
      · subst i
        have he := cap true
        simp [stake,market,attach,edge,liftV,diag,bridgeRole]
        omega
      · simpa [stake,market,attach,edge,liftV,diag,bridgeRole,hi] using ho

def PositiveWitness {I X : Type} (M : Market I X) := ∀ a i j, 0 < M.view a i j →
    ∃ w, M.item a i j w ∧ 0 < w

theorem edgeWitness (gs) : PositiveWitness (edge gs) := by
  intro a i j
  change 0 < view gs a i j → ∃ w, item gs a i j w ∧ 0 < w
  induction gs with
  | nil => intro h; exact False.elim (Nat.not_lt_zero _ h)
  | cons g gs ih =>
    intro pos
    by_cases he : a.1 = j ∧ 0 < g i
    · exact ⟨g i,Or.inl ⟨he.1,rfl⟩,he.2⟩
    · have ht : 0 < view gs a.2 i j := by
        by_cases hj : a.1 = j <;> simp [view,hj] at * <;> omega
      obtain ⟨w,hw,pw⟩ := ih a.2 ht
      exact ⟨w,Or.inr hw,pw⟩

theorem liftedWitness {I : Type} (v : I → I → Nat) (P : I → I → Nat → Prop)
    (h : ∀ i j, 0 < v i j → ∃ w, P i j w ∧ 0 < w) (i j : Option I)
    (pos : 0 < liftV v i j) : ∃ w, liftP P i j w ∧ 0 < w := by
  cases i <;> cases j <;> simp [liftV,liftP] at * <;> apply h <;> assumption

theorem treeWitness {n} (t : Tree n) : PositiveWitness (market t) := by
  induction t with
  | root => intro _ _ _ h; exact False.elim (Nat.not_lt_zero _ h)
  | branch t p gs ih =>
    intro a i j pos
    change 0 < liftV _ i j + liftV _ (bridgeRole p i) (bridgeRole p j) at pos
    by_cases ho : 0 < liftV ((market t).view a.1) i j
    · obtain ⟨w,hw,pw⟩ := liftedWitness _ _ (ih a.1) i j ho
      exact ⟨w,Or.inl hw,pw⟩
    · have hn : 0 < liftV ((edge gs).view a.2) (bridgeRole p i) (bridgeRole p j) := by omega
      obtain ⟨w,hw,pw⟩ := liftedWitness _ _ (edgeWitness gs a.2) _ _ hn
      exact ⟨w,Or.inr hw,pw⟩

def EF1 {I X : Type} (M : Market I X) (a : X) := ∀ i j,
  M.view a i j ≤ M.view a i i ∨ ∃ w, M.item a i j w ∧ M.view a i j ≤ M.view a i i + w

theorem efx_implies_ef1 {I X : Type} {M : Market I X} (h : PositiveWitness M) {a}
    (ex : M.EFX a) : EF1 M a := by
  intro i j
  by_cases he : M.view a i j ≤ M.view a i i
  · exact Or.inl he
  · obtain ⟨w,hw,pw⟩ := h a i j (by omega)
    exact Or.inr ⟨w,hw,ex _ _ _ hw pw⟩

theorem main_result {n} (t : Tree n) : ∃ a b,
    (market t).EFcoin a b ∧ (market t).EFX a ∧ (market t).EFX b ∧
    EF1 (market t) a ∧ EF1 (market t) b ∧ FullPO t a ∧ FullPO t b ∧
    ∀ i, stake t i ≤ (market t).view a i i + (market t).view b i i := by
  obtain ⟨a,b,⟨ex,ha,hb,hp,hq⟩,half⟩ := forest_half t
  exact ⟨a,b,ex,ha,hb,efx_implies_ef1 (treeWitness t) ha,
    efx_implies_ef1 (treeWitness t) hb,unrestricted t a hp,unrestricted t b hq,half⟩

/- Each row is a good. In the first state good i goes to i (value 1);
   in the second state it goes to successor i (value 2). -/
inductive Three where | A | B | C deriving DecidableEq
open Three
def next : Three → Three | A => B | B => C | C => A
def triVal (g i : Three) : Nat := if i = g then 1 else if i = next g then 2 else 0
def triOwner (s : Bool) (g : Three) := if s then next g else g
def contribution (s : Bool) (i j g : Three) :=
  if triOwner s g = j then triVal g i else 0
def triView (s : Bool) (i j : Three) :=
  contribution s i j A + contribution s i j B + contribution s i j C
def cycleMarket : Market Three Bool where
  view := triView
  item s i j w := ∃ g, triOwner s g = j ∧ triVal g i = w

theorem triangle_fair : cycleMarket.EFcoin false true ∧ cycleMarket.EFX false ∧
    cycleMarket.EFX true := by
  have ex : ∀ s, cycleMarket.EFX s := by
    intro s i j w hw _
    obtain ⟨g,hg,rfl⟩ := hw
    change triView s i j ≤ triView s i i + triVal g i
    cases s <;> cases i <;> cases j <;> cases g <;> simp [triOwner,next] at hg <;> decide
  refine ⟨?_,ex false,ex true⟩
  intro i j
  cases i <;> cases j <;> decide

theorem triangle_strict_gain : ∀ i, triView false i i < triView true i i := by
  intro i; cases i <;> decide

theorem triangle_bad_state : ¬ cycleMarket.PO false := by
  intro h
  have no := h true (fun i => Nat.le_of_lt (triangle_strict_gain i)) A
  exact Nat.not_le_of_gt (triangle_strict_gain A) no

def triLocal (g : Three) : Items := [fun i => if i then triVal g (next g) else triVal g g]

theorem triangle_edges_efficient (g : Three) (s : Bool) : (edge (triLocal g)).PO (s,()) := by
  intro z h i
  obtain ⟨z,_⟩ := z
  have hl := h false
  have hr := h true
  cases g <;> cases s <;> cases z <;> cases i <;>
    simp [triLocal,edge,view,triVal,next] at * <;> omega

theorem two_states_necessary : ¬ ∃ a, (edge [fun _ => 1]).EFcoin a a := by
  rintro ⟨a,h⟩
  obtain ⟨b,_⟩ := a
  have h1 := h false true
  have h2 := h true false
  cases b <;> simp [edge, view] at *

#print axioms main_result
#print axioms triangle_bad_state
#print axioms triangle_edges_efficient
#print axioms triangle_fair
#print axioms two_states_necessary

/- Three common claimants of just one good already preclude a fair coin
   on two states, irrespective of efficiency. A uniform three-way lottery works. -/
def commonGood : Market Three Three where
  view winner _ holder := if winner = holder then 1 else 0
  item winner _ holder w := winner = holder ∧ w = 1

theorem three_need_more : ¬ ∃ a b, commonGood.EFcoin a b := by
  rintro ⟨a,b,h⟩
  have x := h A B
  have y := h B C
  have z := h C A
  cases a <;> cases b <;> simp [commonGood] at *

#print axioms three_need_more

end FairForest

