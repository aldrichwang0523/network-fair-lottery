import Forest
namespace OneCycle
open FairForest
/- An indexed finite cycle. Reachability in both directions is part of the
   definition; three distinct consecutive vertices rule out parallel sides. -/
def walk {V : Type} (f : V → V) (v : V) : Nat → V
  | 0 => v
  | n+1 => f (walk f v n)

structure Ring (V : Type) where
  next : V → V
  prev : V → V
  np : ∀ i, next (prev i) = i
  pn : ∀ i, prev (next i) = i
  distinct : ∀ i, next i ≠ i
  distinct2 : ∀ i, next i ≠ prev i
  forward : ∀ i j, ∃ n, walk next i n = j
  backward : ∀ i j, ∃ n, walk prev i n = j

theorem spread {V : Type} {f : V → V} {P : V → Prop}
    (reachable : ∀ i j, ∃ n, walk f i n = j) (step : ∀ i, P i → P (f i))
    {a} (seed : P a) (j) : P j := by
  obtain ⟨n,rfl⟩ := reachable a j
  induction n with
  | zero => exact seed
  | succ n ih => exact step _ ih

variable {V : Type} [DecidableEq V]
abbrev Allocation (gs : V → Items) := (i : V) → Plan (gs i)
def L (gs : V → Items) (a : Allocation gs) (i) := view (gs i) (a i) false false
def R (gs : V → Items) (a : Allocation gs) (i) := view (gs i) (a i) true true
def own (c : Ring V) (gs : V → Items) (a : Allocation gs) (i) :=
  L gs a i + R gs a (c.prev i)
def viewed (c : Ring V) (gs : V → Items) (a : Allocation gs) (i j : V) :=
  if j = i then own c gs a i
  else if j = c.next i then view (gs i) (a i) false true
  else if j = c.prev i then view (gs (c.prev i)) (a (c.prev i)) true false
  else 0
/- Records all positive items relevant to EFX+. An item worth zero to
   the observer is immaterial to both EFX+ and EF1. -/
def held (c : Ring V) (gs : V → Items) (a : Allocation gs) (i j : V) (w : Nat) :=
  if j = i then item (gs i) (a i) false false w ∨
    item (gs (c.prev i)) (a (c.prev i)) true true w
  else if j = c.next i then item (gs i) (a i) false true w
  else if j = c.prev i then item (gs (c.prev i)) (a (c.prev i)) true false w
  else False
def marketC (c : Ring V) (gs : V → Items) : Market V (Allocation gs) :=
  ⟨viewed c gs, held c gs⟩
def localPO (gs : V → Items) (a : Allocation gs) := ∀ i, (edge (gs i)).PO (a i)
def gainL (gs : V → Items) (a b : Allocation gs) (i : V) : Int :=
  (L gs b i : Int) - L gs a i
def gainR (gs : V → Items) (a b : Allocation gs) (i : V) : Int :=
  (R gs b i : Int) - R gs a i

theorem circulation (c : Ring V) (gs) (a b : Allocation gs) (hpo : localPO gs a)
    (weak : ∀ i, own c gs a i ≤ own c gs b i)
    (strict : ∃ i, own c gs a i < own c gs b i) :
    (∀ i, 0 < gainR gs a b i ∧ gainL gs a b i < 0) ∨
    (∀ i, 0 < gainL gs a b i ∧ gainR gs a b i < 0) := by
  have opp (i) : (0 < gainR gs a b i → gainL gs a b i < 0) ∧
      (0 < gainL gs a b i → gainR gs a b i < 0) := by
    have t := hpo i (b i)
    change (∀ j, view _ _ j j ≤ view _ _ j j) → ∀ j, view _ _ j j ≤ view _ _ j j at t
    unfold gainR gainL R L
    constructor <;> intro hp <;> apply Int.lt_of_not_ge <;> intro hn
    · have bad := t (fun j => by cases j <;> omega) true
      omega
    · have bad := t (fun j => by cases j <;> omega) false
      omega
  have net (i) : 0 ≤ gainL gs a b i + gainR gs a b (c.prev i) := by
    have h := weak i
    unfold own at h
    unfold gainL gainR
    omega
  obtain ⟨v,hv⟩ := strict
  have seed : 0 < gainL gs a b v ∨ 0 < gainR gs a b (c.prev v) := by
    unfold own at hv
    unfold gainL gainR
    omega
  rcases seed with h | h
  · right
    have step (i) (pos : 0 < gainL gs a b i) : 0 < gainL gs a b (c.next i) := by
      have neg := (opp i).2 pos
      have nn := net (c.next i)
      rw [c.pn] at nn
      omega
    intro i
    have pos := spread c.forward step h i
    exact ⟨pos,(opp i).2 pos⟩
  · left
    have step (i) (pos : 0 < gainR gs a b i) : 0 < gainR gs a b (c.prev i) := by
      have neg := (opp i).1 pos
      have nn := net i
      omega
    intro i
    have pos := spread c.backward step h i
    exact ⟨pos,(opp i).1 pos⟩

theorem blocked (c : Ring V) (gs) (a : Allocation gs) (hp : localPO gs a)
    (p q : V) (noR : ∀ b, gainR gs a b p ≤ 0) (noL : ∀ b, gainL gs a b q ≤ 0) :
    (marketC c gs).PO a := by
  intro b hb j
  have weak : ∀ i, own c gs a i ≤ own c gs b i := by
    intro i; simpa [marketC,viewed] using hb i
  change viewed c gs b j j ≤ viewed c gs a j j
  simp only [viewed,if_pos rfl]
  apply Nat.le_of_not_gt
  intro h
  rcases circulation c gs a b hp weak ⟨j,h⟩ with allR | allL
  · have := (allR p).1; have := noR b; omega
  · have := (allL q).1; have := noL b; omega

theorem fair_state (c : Ring V) (gs) (a : Allocation gs)
    (h : ∀ i, (edge (gs i)).EFX (a i)) : (marketC c gs).EFX a := by
  intro i j w hw pos
  change held c gs a i j w at hw
  change viewed c gs a i j ≤ viewed c gs a i i + w
  by_cases hij : j = i
  · subst j; omega
  by_cases hn : j = c.next i
  · have h' := h i false true w (by simpa only [held,if_neg hij,if_pos hn,edge] using hw) pos
    change view _ _ false true ≤ L gs a i + w at h'
    simp only [viewed,if_neg hij,if_pos hn,if_pos rfl,if_true,own]; omega
  by_cases hprev : j = c.prev i
  · have h' := h (c.prev i) true false w (by simpa only [held,if_neg hij,if_neg hn,if_pos hprev,edge] using hw) pos
    change view _ _ true false ≤ R gs a (c.prev i) + w at h'
    simp only [viewed,if_neg hij,if_neg hn,if_pos hprev,if_pos rfl,if_true,own]; omega
  · simp [viewed,hij,hn,hprev]

theorem fair_coin (c : Ring V) (gs) (a b : Allocation gs)
    (h : ∀ i, (edge (gs i)).EFcoin (a i) (b i)) :
    (marketC c gs).EFcoin a b := by
  intro i j
  change viewed c gs a i j + viewed c gs b i j ≤ viewed c gs a i i + viewed c gs b i i
  by_cases hij : j = i
  · subst j; omega
  by_cases hn : j = c.next i
  · have h' := h i false true
    change _ ≤ L gs a i + L gs b i at h'
    simp only [viewed,if_neg hij,if_pos hn,if_pos rfl,if_true,own]; change view _ _ _ _ + view _ _ _ _ ≤ _ at h'; omega
  by_cases hprev : j = c.prev i
  · have h' := h (c.prev i) true false
    change _ ≤ R gs a (c.prev i) + R gs b (c.prev i) at h'
    simp only [viewed,if_neg hij,if_neg hn,if_pos hprev,if_pos rfl,if_true,own]; change view _ _ _ _ + view _ _ _ _ ≤ _ at h'; omega
  · simp [viewed,hij,hn,hprev,own]

def share (c : Ring V) (gs : V → Items) (i) :=
  total (gs i) false + total (gs (c.prev i)) true
theorem half_coin (c : Ring V) (gs) (a b : Allocation gs)
    (h : ∀ i, (edge (gs i)).EFcoin (a i) (b i)) (i) :
    share c gs i ≤ own c gs a i + own c gs b i := by
  have x := edge_half _ (h i) false
  have y := edge_half _ (h (c.prev i)) true
  unfold share own L R; omega

/- An unrestricted challenger gives every individual good to an arbitrary
   vertex. localPlan sends an outsider's good back to an endpoint. -/
def role (c : Ring V) (i j : V) : Option Bool :=
  if j = i then some false else if j = c.next i then some true else none
def rawUtility (c : Ring V) (gs : V → Items) (z : (i : V) → Recipients V (gs i)) (i) :=
  actualEdge (gs i) (z i) (role c i) false +
  actualEdge (gs (c.prev i)) (z (c.prev i)) (role c (c.prev i)) true
def fullPO (c : Ring V) (gs) (a : Allocation gs) :=
  ∀ z, (∀ i, own c gs a i ≤ rawUtility c gs z i) → ∀ i, rawUtility c gs z i ≤ own c gs a i

theorem full_of_po (c : Ring V) (gs) (a : Allocation gs) (h : (marketC c gs).PO a) :
    fullPO c gs a := by
  intro z hz i
  let b : Allocation gs := fun j => localPlan (gs j) (z j) (role c j)
  have rep (j) : rawUtility c gs z j ≤ own c gs b j :=
    Nat.add_le_add (repair_edge _ _ _ false) (repair_edge _ _ _ true)
  have le := h b (fun j => by simpa [marketC,viewed] using Nat.le_trans (hz j) (rep j)) i
  exact Nat.le_trans (rep i) (by simpa [marketC,viewed] using le)


structure BlockCoin (gs : Items) where
  a : Plan gs
  b : Plan gs
  good : (edge gs).GoodCoin a b
  capR : ∀ z, view gs z true true ≤ view gs a true true
  capL : ∀ z, view gs z false false ≤ view gs b false false

theorem one_good (g : Bool → Nat) : Nonempty (BlockCoin [g]) := by
  let a : Plan [g] := (decide (0 < g true),())
  let b : Plan [g] := (decide (g false = 0),())
  have eff (z : Plan [g])
      (ok : (z.1 = true → g true = 0 → g false = 0) ∧
            (z.1 = false → g false = 0 → g true = 0)) : (edge [g]).PO z := by
    intro t h i
    have hl := h false
    have hr := h true
    obtain ⟨u,_⟩ := z
    obtain ⟨v,_⟩ := t
    cases u <;> cases v <;> cases i <;> simp [edge,view] at * <;> omega
  have ex (z : Plan [g]) : (edge [g]).EFX z := by
    intro i j w hw _
    change (z.1 = j ∧ g i = w) ∨ False at hw
    rcases hw with ⟨e,rfl⟩ | h
    · simp [edge,view,e] <;> omega
    · contradiction
  refine ⟨⟨a,b,⟨?_,ex a,ex b,eff a ?_,eff b ?_⟩,?_,?_⟩⟩
  · intro i j
    cases i <;> cases j <;> cases hl : g false <;> cases hr : g true <;>
      simp [edge,view,a,b,hl,hr] <;> omega
  · by_cases h : 0 < g true <;> simp [a,h] <;> omega
  · by_cases h : g false = 0 <;> simp [b,h] <;> omega
  · intro z
    obtain ⟨u,_⟩ := z
    cases u <;> by_cases h : 0 < g true <;> simp [view,a,h] <;> omega
  · intro z
    obtain ⟨u,_⟩ := z
    cases u <;> by_cases h : g false = 0 <;> simp [view,b,h] <;> omega

theorem reverseCoin {I X} {M : Market I X} {a b} (h : M.GoodCoin a b) :
    M.GoodCoin b a := by
  refine ⟨?_,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩
  intro i j
  simpa only [Nat.add_comm] using h.1 i j

structure Pair (gs : Items) where
  a : Plan gs
  b : Plan gs
  good : (edge gs).GoodCoin a b

theorem two_blocks (c : Ring V) (gs : V → Items) (p q : V) (ne : p ≠ q)
    (u : BlockCoin (gs p)) (v : BlockCoin (gs q)) :
    ∃ a b : Allocation gs, (∀ i, (edge (gs i)).GoodCoin (a i) (b i)) ∧
      (marketC c gs).GoodCoin a b ∧ fullPO c gs a ∧ fullPO c gs b ∧
      (∀ i, share c gs i ≤ own c gs a i + own c gs b i) := by

  have pick (i : V) : Nonempty (Pair (gs i)) := by
    obtain ⟨a,b,h⟩ := two_person (gs i)
    exact ⟨⟨a,b,h⟩⟩
  let pair (i : V) : Pair (gs i) :=
    if e : i = p then e ▸ (⟨u.a,u.b,u.good⟩ : Pair (gs p))
    else if e : i = q then e ▸ (⟨v.b,v.a,reverseCoin v.good⟩ : Pair (gs q))
    else Classical.choice (pick i)
  let a : Allocation gs := fun i => (pair i).a
  let b : Allocation gs := fun i => (pair i).b
  have h (i : V) : (edge (gs i)).GoodCoin (a i) (b i) := (pair i).good
  have pa := blocked c gs a (fun i => (h i).2.2.2.1) p q
  have pb := blocked c gs b (fun i => (h i).2.2.2.2) q p
  have pA : (marketC c gs).PO a := by
    apply pa
    · intro z; have hh := u.capR (z p); simp [gainR,R,a,pair] ; omega
    · intro z; have hh := v.capL (z q); simp [gainL,L,a,pair,Ne.symm ne]; omega
  have pB : (marketC c gs).PO b := by
    apply pb
    · intro z; have hh := v.capR (z q); simp [gainR,R,b,pair,Ne.symm ne]; omega
    · intro z; have hh := u.capL (z p); simp [gainL,L,b,pair]; omega
  refine ⟨a,b,h,⟨fair_coin c gs a b (fun i => (h i).1),
      fair_state c gs a (fun i => (h i).2.1),fair_state c gs b (fun i => (h i).2.2.1),
      pA,pB⟩,full_of_po c gs a pA,full_of_po c gs b pB,half_coin c gs a b (fun i => (h i).1)⟩

theorem two_singletons (c : Ring V) (gs : V → Items) (p q : V) (ne : p ≠ q)
    (gp gq : Bool → Nat) (ep : gs p = [gp]) (eq : gs q = [gq]) :
    ∃ a b : Allocation gs, (∀ i, (edge (gs i)).GoodCoin (a i) (b i)) ∧
      (marketC c gs).GoodCoin a b ∧ fullPO c gs a ∧ fullPO c gs b ∧
      (∀ i, share c gs i ≤ own c gs a i + own c gs b i) := by
  have hp : Nonempty (BlockCoin (gs p)) := ep ▸ one_good gp
  have hq : Nonempty (BlockCoin (gs q)) := eq ▸ one_good gq
  obtain ⟨u⟩ := hp
  obtain ⟨v⟩ := hq
  exact two_blocks c gs p q ne u v


/- Necessity, in a homogeneous subdomain. Counts k_i measure the units held
   by the left endpoint. This IS the entire endpoint-allocation space up to
   relabeling identical goods; each unit is worth 1 to the left and 2 to the right. -/
def feasible (m k : V → Nat) := ∀ i, k i ≤ m i
def countOwn (c : Ring V) (m k : V → Nat) (i) :=
  k i + 2 * (m (c.prev i) - k (c.prev i))
def countPO (c : Ring V) (m k : V → Nat) := ∀ b, feasible m b →
  (∀ i, countOwn c m k i ≤ countOwn c m b i) → ∀ i, countOwn c m b i ≤ countOwn c m k i

/- The two EF1 inequalities, expressed in utility units after deleting one
   good (value 1 for the left, 2 for the right). The right-hand allowance also
   handles the empty-bundle case because then the unrelaxed inequality holds. -/
def bilateralEF1 (m k : V → Nat) := ∀ i,
  (m i - k i) ≤ k i + 1 ∧ 2 * k i ≤ 2 * (m i - k i) + 2

theorem rotate_one (c : Ring V) (m k : V → Nat) (ok : feasible m k)
    (has : ∀ i, 0 < k i) : ∃ b, feasible m b ∧
      ∀ i, countOwn c m b i = countOwn c m k i + 1 := by
  refine ⟨fun i => k i - 1,fun i => Nat.le_trans (Nat.sub_le _ _) (ok i),?_⟩
  intro i
  have h := has i
  have p := has (c.prev i)
  have q := ok (c.prev i)
  unfold countOwn
  simp only
  omega

theorem bad_state (c : Ring V) (m k : V → Nat) (i : V) (ok : feasible m k)
    (has : ∀ j, 0 < k j) : ¬ countPO c m k := by
  obtain ⟨b,hb,hgain⟩ := rotate_one c m k ok has
  intro h
  have weak (j) : countOwn c m k j ≤ countOwn c m b j := by rw [hgain]; omega
  have cap := h b hb weak i
  have gain := hgain i
  omega

/- S indexes the states of positive probability. On a singleton, ex-ante
   bilateral EF implies some supported state assigns the unit to the left.
   This weak necessary condition suffices; no independence assumption occurs. -/
theorem obstruction {S : Type} (c : Ring V) (m : V → Nat) (p : V) (s0 : S)
    (nonemptyEdges : ∀ i, 0 < m i) (rest : ∀ i, i ≠ p → 2 ≤ m i)
    (k : S → V → Nat) (ok : ∀ s, feasible m (k s))
    (fair : ∀ s, bilateralEF1 m (k s))
    (access : m p = 1 → ∃ s, 0 < k s p) :
    ∃ s, ¬ countPO c m (k s) := by
  have onLarge (s : S) (i : V) (h : 2 ≤ m i) : 0 < k s i := by
    have f := (fair s i).1
    omega
  by_cases h : m p = 1
  · obtain ⟨s,hs⟩ := access h
    refine ⟨s,bad_state c m (k s) p (ok s) ?_⟩
    intro i
    by_cases e : i = p
    · simpa [e] using hs
    · exact onLarge s i (rest i e)
  · refine ⟨s0,bad_state c m (k s0) p (ok s0) ?_⟩
    intro i
    by_cases e : i = p
    · subst i
      have := nonemptyEdges p
      exact onLarge _ _ (by omega)
    · exact onLarge _ _ (rest i e)

/- A purely global solution for the SAME (1,2) family whenever neighboring
   multiplicities obey m_i ≤ 2 m_prev. It gives all goods to right endpoints. -/
theorem all_right_global (c : Ring V) (m : V → Nat)
    (balance : ∀ i, m i ≤ 2 * m (c.prev i)) :
    (∀ i, m i + 2 * m (c.prev i) ≤ 2 * countOwn c m (fun _ => 0) i) := by
  intro i
  have := balance i
  simp [countOwn]
  omega

/- A direct efficiency proof: any challenger weakly improves all agents only
   if k_i ≥ 2 k_prev everywhere; a positive k would then increase strictly
   around the ring back to its starting point. -/
theorem all_right_po (c : Ring V) (m : V → Nat) : countPO c m (fun _ => 0) := by
  intro b fb weak
  have step (i) : 2 * b i ≤ b (c.next i) := by
    have h := weak (c.next i)
    simp [countOwn,c.pn] at h
    have hh := fb i
    omega
  have zero (i) : b i = 0 := by
    by_cases h : b i = 0
    · exact h
    · have up := step i
      have hlt : b i < b (c.next i) := by omega
      have monotone (j) (hj : b i < b j) : b i < b (c.next j) := by
        have := step j; omega
      have contra := spread c.forward monotone hlt i
      omega
  intro i
  simp [countOwn,zero]

#print axioms circulation
#print axioms two_singletons
#print axioms obstruction
#print axioms all_right_po


/- A stronger GLOBAL existence theorem on the entire homogeneous (1,2)
   domain, including arbitrary multiplicities. Positive item values are
   identical within each directed side of an edge, hence EF1 and EFX+
   give the same deletion inequalities here. -/
def globalDel (c : Ring V) (m k : V → Nat) := ∀ i,
  m i - k i ≤ countOwn c m k i + 1 ∧
  2 * k (c.prev i) ≤ countOwn c m k i + 2

theorem count_po_iff (c : Ring V) (m k : V → Nat) (p : V) (ok : feasible m k) :
    countPO c m k ↔ ∃ j, k j = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have pos (j) : 0 < k j := by
      by_cases hj : k j = 0
      · exact False.elim (no ⟨j,hj⟩)
      · omega
    exact bad_state c m k p ok pos h
  · rintro ⟨j,hj⟩ b fb weak
    let d (i : V) : Int := (b i : Int) - k i
    have step (i) : 2 * d i ≤ d (c.next i) := by
      have h := weak (c.next i)
      simp [countOwn,c.pn] at h
      have a := ok i
      have a' := fb i
      dsimp [d]
      omega
    have nonneg := spread c.forward (P := fun i => 0 ≤ d i)
      (fun i hh => by have := step i; omega) (a:=j) (by simp [d,hj] <;> omega)
    have eq (i) : b i = k i := by
      have h0 := nonneg i
      have hle : d i ≤ 0 := by
        apply Classical.byContradiction
        intro h
        have s := step i
        have inc : d i < d (c.next i) := by omega
        have impossible := spread c.forward (P := fun u => d i < d u)
          (fun u hu => by have := step u; omega) inc i
        omega
      dsimp [d] at h0 hle
      omega
    intro i
    simp [countOwn,eq]

theorem has_smallest (f : V → Nat) (p : V) : ∃ j, ∀ i, f j ≤ f i := by
  have aux (n : Nat) : ∀ v : V, f v = n → ∃ j, ∀ i, f j ≤ f i := by
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      intro v eq
      by_cases hl : ∃ i, f i < f v
      · obtain ⟨i,hi⟩ := hl
        exact ih (f i) (by omega) i rfl
      · exact ⟨v,fun i => Nat.le_of_not_gt (fun hi => hl ⟨i,hi⟩)⟩
  exact aux (f p) p rfl

theorem pareto_rotate (c : Ring V) (m k : V → Nat) (p : V) (ok : feasible m k)
    (fair : globalDel c m k) :
    ∃ b, feasible m b ∧ globalDel c m b ∧ countPO c m b ∧
      (∀ i, countOwn c m k i ≤ countOwn c m b i) := by
  obtain ⟨j,hj⟩ := has_smallest k p
  let b i := k i - k j
  have fb : feasible m b := fun i => Nat.le_trans (Nat.sub_le _ _) (ok i)
  have gain (i) : countOwn c m b i = countOwn c m k i + k j := by
    have := hj i
    have := hj (c.prev i)
    have := ok (c.prev i)
    simp only [countOwn,b]
    omega
  refine ⟨b,fb,?_,(count_po_iff c m b p fb).2 ⟨j,by simp [b]⟩,?_⟩
  · intro i
    have h := fair i
    have := hj i
    have := hj (c.prev i)
    have := ok i
    rw [gain]
    simp only [b]
    omega
  · intro i; rw [gain]; omega

theorem homogeneous_any_cycle (c : Ring V) (m : V → Nat) (p : V) :
    ∃ a b, feasible m a ∧ feasible m b ∧ globalDel c m a ∧ globalDel c m b ∧
      countPO c m a ∧ countPO c m b ∧
      (∀ i, m i + 2*m (c.prev i) ≤ countOwn c m a i + countOwn c m b i) := by
  let l i := m i / 2
  let r i := m i - l i
  have hl : feasible m l := by intro i; dsimp [l]; omega
  have hr : feasible m r := by intro i; dsimp [r,l]; omega
  have fl : globalDel c m l := by
    intro i; simp [countOwn,l]; omega
  have fr : globalDel c m r := by
    intro i; simp [countOwn,r,l]; omega
  obtain ⟨a,fa,ea,pa,ha⟩ := pareto_rotate c m l p hl fl
  obtain ⟨b,fb,eb,pb,hb⟩ := pareto_rotate c m r p hr fr
  refine ⟨a,b,fa,fb,ea,eb,pa,pb,?_⟩
  intro i
  have s := ha i
  have t := hb i
  simp only [countOwn,r,l] at s t
  unfold countOwn
  omega

#print axioms homogeneous_any_cycle
#print axioms count_po_iff


def token : Bool → Nat | false => 1 | true => 2
def goods : Nat → Items | 0 => [] | n+1 => token :: goods n
def leftCount : (n : Nat) → Plan (goods n) → Nat
  | 0, _ => 0
  | n+1, a => (if a.1 then 0 else 1) + leftCount n a.2
theorem leftBound (n) (a : Plan (goods n)) : leftCount n a ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih a.2
    cases h : a.1 <;> simp [leftCount,h] <;> omega

def encode : (n k : Nat) → Plan (goods n)
  | 0, _ => ()
  | n+1, 0 => (true,encode n 0)
  | n+1, k+1 => (false,encode n k)

theorem encode_ok (n k) (h : k ≤ n) : leftCount n (encode n k) = k := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k; rfl
  | succ n ih =>
    cases k with
    | zero => simp [encode,leftCount,ih 0 (Nat.zero_le _)]
    | succ k => simp [encode,leftCount,ih k (by omega)]; omega

theorem countView (n) (a : Plan (goods n)) (i j : Bool) :
    view (goods n) a i j =
    (if i then 2 else 1) * (if j then n - leftCount n a else leftCount n a) := by
  induction n with
  | zero => cases i <;> cases j <;> rfl
  | succ n ih =>
    have bound := leftBound n a.2
    cases h : a.1 <;> cases i <;> cases j <;>
      simp [goods,view,token,leftCount,h,ih] at * <;> omega

theorem tokenWeight (n) (a : Plan (goods n)) (i j w)
    (hw : item (goods n) a i j w) : w = token i := by
  induction n with
  | zero => exact hw.elim
  | succ n ih =>
    rcases hw with h | h
    · exact h.2.symm
    · exact ih a.2 h

def realPlan (m k : V → Nat) : Allocation (fun i => goods (m i)) :=
  fun i => encode (m i) (k i)
def readCounts (m : V → Nat) (a : Allocation (fun i => goods (m i))) (i : V) :=
  leftCount (m i) (a i)

theorem ownCounts (c : Ring V) (m) (a : Allocation (fun i => goods (m i))) (i) :
    own c _ a i = countOwn c m (readCounts m a) i := by
  simp [own,countOwn,L,R,countView,readCounts]

theorem readReal (m k : V → Nat) (h : feasible m k) :
    readCounts m (realPlan m k) = k := by
  funext i
  exact encode_ok _ _ (h i)

theorem real_po (c : Ring V) (m k : V → Nat) (ok : feasible m k) (h : countPO c m k) :
    (marketC c _).PO (realPlan m k) := by
  intro b hb i
  have d (j) := hb j
  simp [marketC,viewed,ownCounts,readReal _ _ ok] at d ⊢
  exact h _ (fun j => leftBound _ (b j)) d i

theorem real_efx (c : Ring V) (m k : V → Nat) (ok : feasible m k) (h : globalDel c m k) :
    (marketC c _).EFX (realPlan m k) := by
  intro i j w hw _
  change held c _ (realPlan m k) i j w at hw
  change viewed c _ (realPlan m k) i j ≤ viewed c _ (realPlan m k) i i + w
  have f := h i
  by_cases hj : j = i
  · subst j; omega
  by_cases hn : j = c.next i
  · simp only [held,if_neg hj,if_pos hn] at hw
    have e := tokenWeight _ _ false true _ hw
    simp only [viewed,if_neg hj,if_pos hn,if_pos rfl,if_true,ownCounts,readReal _ _ ok]
    simp [realPlan,countView,encode_ok _ _ (ok i),token] at e ⊢
    subst w; exact f.1
  by_cases hp : j = c.prev i
  · simp only [held,if_neg hj,if_neg hn,if_pos hp] at hw
    have e := tokenWeight _ _ true false _ hw
    simp only [viewed,if_neg hj,if_neg hn,if_pos hp,if_pos rfl,if_true,ownCounts,readReal _ _ ok]
    simp [realPlan,countView,encode_ok _ _ (ok (c.prev i)),token] at e ⊢
    subst w; exact f.2
  · simp [held,hj,hn,hp] at hw

theorem half_to_ef (c : Ring V) (gs) (a b : Allocation gs)
    (h : ∀ i, share c gs i ≤ own c gs a i + own c gs b i) :
    (marketC c gs).EFcoin a b := by
  intro i j
  change viewed _ _ _ _ _ + viewed _ _ _ _ _ ≤ viewed _ _ _ _ _ + viewed _ _ _ _ _
  by_cases hj : j = i
  · subst j; omega
  have bound (z : Allocation gs) : viewed c gs z i j + own c gs z i ≤ share c gs i := by
    have x := conserve (gs i) (z i) false false
    have y := conserve (gs (c.prev i)) (z (c.prev i)) true true
    simp at x y
    by_cases hn : j = c.next i
    · simp only [viewed,if_neg hj,if_pos hn,own,L,R,share]; omega
    by_cases hp : j = c.prev i
    · simp only [viewed,if_neg hj,if_neg hn,if_pos hp,own,L,R,share]; omega
    · simp only [viewed,if_neg hj,if_neg hn,if_neg hp,own,L,R,share]; omega
  have := bound a
  have := bound b
  have := h i
  simp only [viewed,if_pos rfl,if_true] at *
  -- Reuse the two bounds with the cross term still folded.
  omega

theorem tokenTotal (n) (i : Bool) : total (goods n) i = (if i then 2 else 1) * n := by
  induction n with
  | zero => simp [goods,total]
  | succ n ih => cases i <;> simp [goods,total,token,ih] <;> omega

theorem homogeneous_full (c : Ring V) (m : V → Nat) (p : V) :
    ∃ a b : Allocation (fun i => goods (m i)), (marketC c _).GoodCoin a b ∧
      fullPO c _ a ∧ fullPO c _ b ∧
      (∀ i, share c (fun j => goods (m j)) i ≤ own c _ a i + own c _ b i) := by
  obtain ⟨a,b,fa,fb,ea,eb,pa,pb,half⟩ := homogeneous_any_cycle c m p
  let x := realPlan m a
  let y := realPlan m b
  have hx := real_po c m a fa pa
  have hy := real_po c m b fb pb
  have hh (i) : share c (fun j => goods (m j)) i ≤ own c _ x i + own c _ y i := by
    have h := half i
    simpa [share,tokenTotal,ownCounts,x,y,readReal _ _ fa,readReal _ _ fb] using h
  exact ⟨x,y,⟨half_to_ef c _ _ _ hh,real_efx c m a fa ea,real_efx c m b fb eb,hx,hy⟩,
    full_of_po c _ _ hx,full_of_po c _ _ hy,hh⟩
#print axioms homogeneous_full


/- Uniform grafting: attach arbitrarily many off-cycle leaves to any seed
   market with a good coin and a per-person total-value lower bound. -/
def Expanded (I : Type) : Nat → Type | 0 => I | n+1 => Option (Expanded I n)
instance expandedEq (I : Type) [DecidableEq I] (n) : DecidableEq (Expanded I n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq I)
  | succ n ih => exact inferInstanceAs (DecidableEq (Option (Expanded I n)))

inductive Branches (I : Type) : Nat → Type where
  | bare : Branches I 0
  | leaf {n} (old : Branches I n) (p : Expanded I n) (g : Items) : Branches I (n+1)

def ExtendedPlan (X : Type) : {n : Nat} → Branches V n → Type
  | _, .bare => X
  | _, .leaf t _ g => ExtendedPlan X t × Plan g

def extended {X : Type} (M : Market V X) : {n : Nat} → (t : Branches V n) →
    Market (Expanded V n) (ExtendedPlan X t)
  | _, .bare => M
  | _, .leaf t p g => attach (extended M t) (edge g) p

def extShare (s : V → Nat) : {n : Nat} → (t : Branches V n) → Expanded V n → Nat
  | _, .bare => s
  | _, .leaf t p g => fun i => diag (extShare s t) i + diag (total g) (bridgeRole p i)

def Certified {I X : Type} (M : Market I X) (s : I → Nat) :=
  ∃ a b, M.GoodCoin a b ∧ ∀ i, s i ≤ M.view a i i + M.view b i i

theorem graft {X} (M : Market V X) (s : V → Nat) (h : Certified M s)
    {n} (t : Branches V n) : Certified (extended M t) (extShare s t) := by
  induction t with
  | bare => exact h
  | leaf t p g ih =>
    obtain ⟨a,b,hc,hs⟩ := ih
    obtain ⟨u,v,hg⟩ := two_person g
    refine ⟨(a,u),(b,v),glue_coin _ _ p hc hg,?_⟩
    have localHalf := edge_half _ hg.1
    intro i
    cases i with
    | none => simpa [extShare,extended,attach,liftV,diag,bridgeRole,edge] using localHalf false
    | some i =>
      have x := hs i
      by_cases eq : i = p
      · subst i
        have y := localHalf true
        simp [extShare,extended,attach,liftV,diag,bridgeRole,edge]; omega
      · simpa [extShare,extended,attach,liftV,diag,bridgeRole,edge,eq] using x

def Free (T : Type) (gs : V → Items) : {n : Nat} → Branches V n → Type
  | _, .bare => (i : V) → Recipients T (gs i)
  | _, .leaf t _ g => Free T gs t × Recipients T g

def asRole (c : Ring V) (i : V) (r : Option V) := r.bind (role c i)
def repaired {T : Type} (c : Ring V) (gs : V → Items) : {n : Nat} → (t : Branches V n) →
    Free T gs t → (T → Option (Expanded V n)) → ExtendedPlan (Allocation gs) t
  | _, .bare, z, loc => fun i => localPlan (gs i) (z i) (fun r => asRole c i (loc r))
  | _, .leaf t p g, z, loc =>
    (repaired c gs t z.1 (fun r => oldLoc (loc r)),
     localPlan g z.2 (fun r => (loc r).bind (bridgeRole p)))

def freeOwn {T : Type} (c : Ring V) (gs : V → Items) : {n : Nat} → (t : Branches V n) →
    Free T gs t → (T → Option (Expanded V n)) → Expanded V n → Nat
  | _, .bare, z, loc, i =>
    actualEdge (gs i) (z i) (fun r => asRole c i (loc r)) false +
    actualEdge (gs (c.prev i)) (z (c.prev i)) (fun r => asRole c (c.prev i) (loc r)) true
  | _, .leaf t p g, z, loc, i =>
    diag (freeOwn c gs t z.1 (fun r => oldLoc (loc r))) i +
    diag (actualEdge g z.2 (fun r => (loc r).bind (bridgeRole p))) (bridgeRole p i)

theorem repair_all {T : Type} (c : Ring V) (gs : V → Items) {n} (t : Branches V n)
    (z : Free T gs t) (loc) (i) : freeOwn c gs t z loc i ≤
      (extended (marketC c gs) t).view (repaired c gs t z loc) i i := by
  induction t with
  | bare =>
    simp [extended,marketC,viewed,own,L,R,repaired,freeOwn]
    exact Nat.add_le_add (repair_edge _ _ _ false) (repair_edge _ _ _ true)
  | leaf t p g ih =>
    let fo := fun r => oldLoc (loc r)
    let fe := fun r => (loc r).bind (bridgeRole p)
    have hb := repair_edge g z.2 fe
    cases i with
    | none => simpa [freeOwn,repaired,extended,attach,bridgeRole,diag,liftV,edge,fe] using hb false
    | some i =>
      have ho := ih z.1 fo i
      by_cases hi : i = p
      · subst i
        simpa [freeOwn,repaired,extended,attach,bridgeRole,diag,liftV,edge,fe,fo]
          using Nat.add_le_add ho (hb true)
      · simpa [freeOwn,repaired,extended,attach,bridgeRole,diag,liftV,edge,hi,fo] using ho

def Unrestricted {n} (c : Ring V) (gs : V → Items) (t : Branches V n)
    (a : ExtendedPlan (Allocation gs) t) := ∀ z : Free (Expanded V n) gs t,
      (∀ i, (extended (marketC c gs) t).view a i i ≤ freeOwn c gs t z some i) →
      ∀ i, freeOwn c gs t z some i ≤ (extended (marketC c gs) t).view a i i

theorem graft_full (c : Ring V) (gs : V → Items) (h : Certified (marketC c gs) (share c gs))
    {n} (t : Branches V n) :
    ∃ a b, (extended (marketC c gs) t).GoodCoin a b ∧ Unrestricted c gs t a ∧
      Unrestricted c gs t b ∧ (∀ i, extShare (share c gs) t i ≤
        (extended (marketC c gs) t).view a i i + (extended (marketC c gs) t).view b i i) := by
  obtain ⟨a,b,hc,half⟩ := graft _ _ h t
  have liftPO (x) (hp : (extended (marketC c gs) t).PO x) : Unrestricted c gs t x := by
    intro z hz i
    have rep := repair_all c gs t z some
    exact Nat.le_trans (rep i) (hp _ (fun j => Nat.le_trans (hz j) (rep j)) i)
  exact ⟨a,b,hc,liftPO _ hc.2.2.2.1,liftPO _ hc.2.2.2.2,half⟩

theorem share_as_view (c : Ring V) (gs : V → Items) {a b : Allocation gs}
    (h : (marketC c gs).GoodCoin a b) (hh : ∀ i, share c gs i ≤ own c gs a i + own c gs b i) :
    Certified (marketC c gs) (share c gs) :=
  ⟨a,b,h,fun i => by simpa [marketC,viewed] using hh i⟩

#print axioms graft_full
end OneCycle


namespace OneCycle
open FairForest
variable {V : Type} [DecidableEq V]
/- Heterogeneous extension. A i is the value at i of an outgoing unit.
   B i is the value at i of an INCOMING unit. Both are observer-specific. -/
def U (c : Ring V) (A B m k : V → Nat) (i : V) :=
  A i * k i + B i * (m (c.prev i) - k (c.prev i))
def efficient (c : Ring V) (A B m k : V → Nat) := ∀ z, feasible m z →
  (∀ i, U c A B m k i ≤ U c A B m z i) → ∀ i, U c A B m z i ≤ U c A B m k i
def deletion (c : Ring V) (A B m k : V → Nat) := ∀ i,
  A i * (m i - k i) ≤ U c A B m k i + A i ∧
  B i * k (c.prev i) ≤ U c A B m k i + B i

theorem cut_efficient (c : Ring V) (A B m k : V → Nat)
    (pos : ∀ i, 0 < A i) (pref : ∀ i, A i ≤ B i) (_ok : feasible m k)
    (j : V) (cut : k j = 0) : efficient c A B m k := by
  intro z fz weak
  have prop (i) (h : k (c.prev i) ≤ z (c.prev i)) : k i ≤ z i := by
    have net := weak i
    have less : m (c.prev i)-z (c.prev i) ≤ m (c.prev i)-k (c.prev i) := by omega
    have mult := Nat.mul_le_mul_left (B i) less
    by_cases e : z i < k i
    · have := Nat.mul_lt_mul_of_pos_left e (pos i)
      unfold U at net; omega
    · omega
  have nonneg (i) : k i ≤ z i := by
    apply spread c.forward (P:=fun v => k v ≤ z v) _ (a:=j) (by simp [cut]) i
    intro v h
    apply prop
    simpa [c.pn] using h
  let d i := z i - k i
  have out (i) : A i * z i = A i * k i + A i * d i := by
    rw [← Nat.mul_add]; congr 1; have := nonneg i; dsimp [d]; omega
  have inc (i) : B i * (m (c.prev i)-k (c.prev i)) =
      B i * (m (c.prev i)-z (c.prev i)) + B i * d (c.prev i) := by
    rw [← Nat.mul_add]; congr 1
    have := nonneg (c.prev i); have := fz (c.prev i); dsimp [d]; omega
  have mono (i) : d (c.prev i) ≤ d i := by
    have h := weak i
    unfold U at h
    rw [out,inc] at h
    have cmp := Nat.mul_le_mul_right (d (c.prev i)) (pref i)
    by_cases e : d i < d (c.prev i)
    · have := Nat.mul_lt_mul_of_pos_left e (pos i); omega
    · omega
  intro i
  have back : d i ≤ d (c.prev i) := by
    apply spread c.forward (P:=fun v => d i ≤ d v) _ (a:=i) (Nat.le_refl _) (c.prev i)
    intro v h
    have hh := mono (c.next v)
    rw [c.pn] at hh
    omega
  have cmp := Nat.le_trans (Nat.mul_le_mul_left (A i) back)
    (Nat.mul_le_mul_right (d (c.prev i)) (pref i))
  unfold U; rw [out,inc]; omega

theorem round_repair (c : Ring V) (A B m k : V → Nat) (p : V)
    (pos : ∀ i, 0 < A i) (pref : ∀ i, A i ≤ B i)
    (rounding : (∀ i, k i = m i / 2) ∨ (∀ i, k i = m i - m i / 2)) :
    ∃ z, feasible m z ∧ deletion c A B m z ∧ efficient c A B m z ∧
      (∀ i, U c A B m k i ≤ U c A B m z i) := by
  obtain ⟨j,hj⟩ := has_smallest k p
  let z i := k i - k j
  have fk (i) : k i ≤ m i := by
    rcases rounding with f|f <;> rw [f] <;> omega
  have fz : feasible m z := fun i => Nat.le_trans (Nat.sub_le _ _) (fk i)
  have counts (i) : m i-z i ≤ z i + (m (c.prev i)-z (c.prev i)) + 1 ∧
      z (c.prev i) ≤ m (c.prev i)-z (c.prev i)+1 := by
    have h := hj i; have hp := hj (c.prev i)
    dsimp [z]
    rcases rounding with f|f <;> simp only [f] at * <;> omega
  refine ⟨z,fz,?_,cut_efficient c A B m z pos pref fz j (by simp [z]),?_⟩
  · intro i
    have h := Nat.mul_le_mul_left (A i) (counts i).1
    have g := Nat.mul_le_mul_left (B i) (counts i).2
    have cmp := Nat.mul_le_mul_right (m (c.prev i)-z (c.prev i)) (pref i)
    have positiveProduct := Nat.zero_le (A i * z i)
    simp only [Nat.mul_add,Nat.mul_one] at h g
    unfold U
    omega
  · intro i
    have x : A i * k i = A i * z i + A i * k j := by
      rw [← Nat.mul_add]; congr 1; have := hj i; dsimp [z]; omega
    have y : B i * (m (c.prev i) - z (c.prev i)) =
        B i * (m (c.prev i)-k (c.prev i)) + B i * k j := by
      rw [← Nat.mul_add]; congr 1
      have := hj (c.prev i); have := fk (c.prev i); dsimp [z]; omega
    have cmp := Nat.mul_le_mul_right (k j) (pref i)
    unfold U; rw [x,y]; omega

theorem aligned_cycle (c : Ring V) (A B m : V → Nat) (p : V)
    (pos : ∀ i, 0 < A i) (pref : ∀ i, A i ≤ B i) :
    ∃ a b, feasible m a ∧ feasible m b ∧ deletion c A B m a ∧ deletion c A B m b ∧
    efficient c A B m a ∧ efficient c A B m b ∧
    (∀ i, A i*m i + B i*m (c.prev i) ≤ U c A B m a i + U c A B m b i) := by
  let l i := m i / 2
  let r i := m i - l i
  obtain ⟨a,fa,ea,pa,ha⟩ := round_repair c A B m l p pos pref (Or.inl (fun _ => rfl))
  obtain ⟨b,fb,eb,pb,hb⟩ := round_repair c A B m r p pos pref (Or.inr (fun _ => rfl))
  have both (i) : l i + r i = m i := by dsimp [l,r]; omega
  have others (i) : (m i - l i) + (m i - r i) = m i := by dsimp [l,r]; omega
  refine ⟨a,b,fa,fb,ea,eb,pa,pb,?_⟩
  intro i
  have x := congrArg (fun v => A i * v) (both i)
  have y := congrArg (fun v => B i * v) (others (c.prev i))
  simp only [Nat.mul_add] at x y
  have h := ha i; have g := hb i
  unfold U at *; omega

#print axioms aligned_cycle
end OneCycle


namespace OneCycle
open FairForest
variable {V : Type} [DecidableEq V]
/- Constant unit values within an edge, with different endpoint values on
   different edges. The constructors still enumerate each good separately. -/
def copies (g : Bool → Nat) : Nat → Items | 0 => [] | n+1 => g :: copies g n
def positions (g : Bool → Nat) : (n : Nat) → Plan (copies g n) → Plan (goods n)
  | 0, _ => ()
  | n+1, a => (a.1,positions g n a.2)
def place (g : Bool → Nat) : (n : Nat) → Plan (goods n) → Plan (copies g n)
  | 0, _ => ()
  | n+1, a => (a.1,place g n a.2)
theorem roundtrip (g) (n) (a : Plan (goods n)) : positions g n (place g n a) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih => cases a; simp only [place,positions,ih]

theorem copiesView (g n) (a : Plan (copies g n)) (i j : Bool) :
    view _ a i j = g i * (if j then n-leftCount n (positions g n a) else leftCount n (positions g n a)) := by
  induction n with
  | zero => simp [copies,leftCount,view]
  | succ n ih =>
    have bound := leftBound n (positions g n a.2)
    cases h : a.1 <;> cases j <;> simp [copies,view,positions,h,leftCount,ih,Nat.mul_add]
    all_goals first | omega | try rw [show n+1-(1+leftCount n (positions g n a.2)) =
      n-leftCount n (positions g n a.2) by omega]
    all_goals rw [show n+1-leftCount n (positions g n a.2) =
      (n-leftCount n (positions g n a.2))+1 by omega, Nat.mul_add]; simp; omega

theorem copiesItem (g n) (a : Plan (copies g n)) (i j w) (h : item _ a i j w) : w = g i := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with h|h
    · exact h.2.symm
    · exact ih a.2 h

theorem copiesTotal (g n i) : total (copies g n) i = g i * n := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih => simp [copies,total,ih,Nat.mul_add]; omega

def price (c : Ring V) (A B : V → Nat) (i : V) (right : Bool) :=
  if right then B (c.next i) else A i
def economy (c : Ring V) (A B m : V → Nat) (i : V) := copies (price c A B i) (m i)
def quantities (c : Ring V) (A B m : V → Nat) (a : Allocation (economy c A B m)) (i : V) :=
  leftCount (m i) (positions (price c A B i) _ (a i))
def allocate (c : Ring V) (A B m k : V → Nat) : Allocation (economy c A B m) :=
  fun i => place (price c A B i) _ (encode (m i) (k i))

theorem realize (c : Ring V) (A B m k : V → Nat) (ok : feasible m k) :
    quantities c A B m (allocate c A B m k) = k := by
  funext i; simp [quantities,allocate,roundtrip,encode_ok _ _ (ok i)]

theorem readU (c : Ring V) (A B m : V → Nat) (a : Allocation (economy c A B m)) (i) :
    own c _ a i = U c A B m (quantities c A B m a) i := by
  simp only [own,L,R,economy,copiesView,price,c.np,U,quantities]
  rfl

theorem aligned_full (c : Ring V) (A B m : V → Nat) (p : V)
    (pos : ∀ i, 0 < A i) (pref : ∀ i, A i ≤ B i) :
    Certified (marketC c (economy c A B m)) (share c (economy c A B m)) := by
  obtain ⟨a,b,fa,fb,ea,eb,pa,pb,hh⟩ := aligned_cycle c A B m p pos pref
  let x := allocate c A B m a
  let y := allocate c A B m b
  have half (i) : share c (economy c A B m) i ≤ own c _ x i + own c _ y i := by
    simp [share,economy,copiesTotal,price,c.np,readU,x,y,realize _ _ _ _ _ fa,realize _ _ _ _ _ fb]
    exact hh i
  have po (k) (fk : feasible m k) (hp : efficient c A B m k) :
      (marketC c _).PO (allocate c A B m k) := by
    intro z weak i
    have hw (j) := weak j
    simp [marketC,viewed,readU,realize _ _ _ _ _ fk] at hw ⊢
    exact hp _ (fun t => leftBound _ _) hw i
  have ex (k) (fk : feasible m k) (he : deletion c A B m k) :
      (marketC c _).EFX (allocate c A B m k) := by
    intro i j w hw _
    change held c _ (allocate c A B m k) i j w at hw
    change viewed c _ (allocate c A B m k) i j ≤ viewed c _ (allocate c A B m k) i i + w
    by_cases hij : j = i
    · subst j; omega
    by_cases hn : j = c.next i
    · simp only [held,if_neg hij,if_pos hn] at hw
      have e := copiesItem _ _ _ false true _ hw
      simp [price] at e
      simp only [viewed,if_neg hij,if_pos hn,if_pos rfl,if_true,readU,realize _ _ _ _ _ fk]
      simp only [economy,copiesView,allocate,roundtrip,encode_ok _ _ (fk i),price] 
      subst w; exact (he i).1
    by_cases hprev : j = c.prev i
    · simp only [held,if_neg hij,if_neg hn,if_pos hprev] at hw
      have e := copiesItem _ _ _ true false _ hw
      simp [price,c.np] at e
      simp only [viewed,if_neg hij,if_neg hn,if_pos hprev,if_pos rfl,if_true,readU,realize _ _ _ _ _ fk]
      simp only [economy,copiesView,allocate,roundtrip,encode_ok _ _ (fk (c.prev i)),price,c.np]
      subst w; exact (he i).2
    · simp [held,hij,hn,hprev] at hw
  exact share_as_view c _ ⟨half_to_ef c _ x y half,ex a fa ea,ex b fb eb,
    po a fa pa,po b fb pb⟩ half

#print axioms aligned_full
end OneCycle


namespace OneCycle
open FairForest
variable {V : Type} [DecidableEq V]

theorem count_from_local (n) (a : Plan (goods n)) (f : EF1 (edge (goods n)) a) :
    n - leftCount n a ≤ leftCount n a + 1 ∧
    2 * leftCount n a ≤ 2 * (n-leftCount n a) + 2 := by
  have x := f false true
  have y := f true false
  constructor
  · rcases x with e|⟨w,hi,e⟩
    · simp [edge,countView] at e; omega
    · have hw := tokenWeight _ _ false true _ hi
      simp [token] at hw
      simp [edge,countView,hw] at e; omega
  · rcases y with e|⟨w,hi,e⟩
    · simp [edge,countView] at e; omega
    · have hw := tokenWeight _ _ true false _ hi
      simp [token] at hw
      simp [edge,countView,hw] at e; omega

theorem po_counts (c : Ring V) (m) (a : Allocation (fun i => goods (m i)))
    (h : (marketC c _).PO a) : countPO c m (readCounts m a) := by
  intro k fk weak i
  have hh := h (realPlan m k) (fun j => by
    simpa [marketC,viewed,ownCounts,readReal _ _ fk] using weak j) i
  simpa [marketC,viewed,ownCounts,readReal _ _ fk] using hh

/- Positive-probability support with arbitrary cardinality. Ex ante fairness
   on a singleton entails some supported state giving the left a positive
   quantity. This conclusion is weaker than a specified distribution. -/
theorem impossible_local_support {S : Type} (c : Ring V) (m : V → Nat) (p : V) (s0 : S)
    (positive : ∀ i, 0 < m i) (rest : ∀ i, i ≠ p → 2 ≤ m i)
    (a : S → Allocation (fun i => goods (m i)))
    (ef : ∀ s i, EF1 (edge (goods (m i))) (a s i))
    (access : m p = 1 → ∃ s, 0 < leftCount (m p) (a s p)) :
    ∃ s, ¬ (marketC c _).PO (a s) := by
  let k s := readCounts m (a s)
  obtain ⟨s,no⟩ := obstruction c m p s0 positive rest k
    (fun s i => leftBound _ _) (fun s i => count_from_local _ _ (ef s i)) access
  exact ⟨s,fun h => no (po_counts c m _ h)⟩

theorem singleton_of_length {l : Items} (h : l.length = 1) : ∃ g, l = [g] := by
  cases l with
  | nil => contradiction
  | cons g l =>
    cases l with
    | nil => exact ⟨g,rfl⟩
    | cons q l => simp at h

theorem goods_length (n) : (goods n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [goods,ih]

def localUniversal (c : Ring V) (m : V → Nat) :=
  ∀ gs : V → Items, (∀ i, (gs i).length = m i) →
    ∃ a b : Allocation gs, (∀ i, (edge (gs i)).GoodCoin (a i) (b i)) ∧
      (marketC c gs).GoodCoin a b ∧ fullPO c gs a ∧ fullPO c gs b ∧
      (∀ i, share c gs i ≤ own c gs a i + own c gs b i)

theorem exact_boundary (c : Ring V) (m : V → Nat) (anchor : V) (nonemptyEdges : ∀ i, 0 < m i) :
    localUniversal c m ↔ ∃ p q, p ≠ q ∧ m p = 1 ∧ m q = 1 := by
  constructor
  · intro hall
    apply Classical.byContradiction
    intro no
    have unique (p q) (hp : m p = 1) (hq : m q = 1) : p = q := by
      by_cases e : p = q
      · exact e
      · exact False.elim (no ⟨p,q,e,hp,hq⟩)
    have distinguished : ∃ p, ∀ j, j ≠ p → 2 ≤ m j := by
      by_cases one : ∃ p, m p = 1
      · obtain ⟨p,hp⟩ := one
        refine ⟨p,?_⟩
        intro j ne
        have h : m j ≠ 1 := fun hj => ne (unique _ _ hj hp)
        have := nonemptyEdges j; omega
      · refine ⟨anchor,?_⟩
        intro j _
        have h : m j ≠ 1 := fun hj => one ⟨j,hj⟩
        have := nonemptyEdges j; omega
    obtain ⟨p,rest⟩ := distinguished
    obtain ⟨a,b,h,global,_⟩ := hall (fun i => goods (m i)) (fun i => goods_length _)
    let pair : Bool → Allocation (fun i => goods (m i)) := fun s => if s then b else a
    have ef (s : Bool) (i : V) : EF1 (edge (goods (m i))) (pair s i) := by
      apply efx_implies_ef1 (edgeWitness _)
      cases s
      · exact (h i).2.1
      · exact (h i).2.2.1
    have access (one : m p = 1) : ∃ s, 0 < leftCount (m p) (pair s p) := by
      have fair := (h p).1 false true
      simp [edge,countView,one] at fair
      by_cases hz : 0 < leftCount (m p) (a p)
      · exact ⟨false,hz⟩
      · refine ⟨true,?_⟩
        change 0 < leftCount (m p) (b p)
        omega
    obtain ⟨s,bad⟩ := impossible_local_support c m p false nonemptyEdges rest pair ef access
    cases s
    · exact bad global.2.2.2.1
    · exact bad global.2.2.2.2
  · rintro ⟨p,q,ne,hp,hq⟩ gs shape
    obtain ⟨gp,ep⟩ := singleton_of_length ((shape p).trans hp)
    obtain ⟨gq,eq⟩ := singleton_of_length ((shape q).trans hq)
    exact two_singletons c gs p q ne gp gq ep eq

#print axioms exact_boundary
#print axioms impossible_local_support
end OneCycle

