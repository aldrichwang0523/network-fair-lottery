import MixedCycle
namespace GeneralGraph
open FairForest MixedCycle OneCycle
abbrev Matrix (n : Nat) := Fin n → Fin n → Nat
/- A vertex enumeration without repetition. Edge multiplicity zero denotes
   nonadjacency; G.value i j is i's own value for one unit of pair {i,j}. -/
structure Data (n : Nat) where
  verts : List (Fin n)
  complete : ∀ i, i ∈ verts
  unique : ∀ i, (verts.filter (fun j => j == i)).length = 1
  m : Matrix n
  sym : ∀ i j, m i j = m j i
  diag : ∀ i, m i i = 0
  value : Matrix n

variable {n : Nat}
def admiss (m k : Matrix n) := ∀ i j, k i j + k j i ≤ m i j
def filled (m k : Matrix n) := ∀ i j, k i j + k j i = m i j
def add (a b : Matrix n) : Matrix n := fun i j => a i j + b i j
def own (g : Data n) (k : Matrix n) (i) := score (fun j => g.value i j * k i j) g.verts
def eff (g : Data n) (m k : Matrix n) := ∀ z, admiss m z →
  (∀ i, own g k i ≤ own g z i) → ∀ i, own g z i ≤ own g k i

theorem plusScore {I} (f h : I → Nat) (ls : List I) :
    score (fun i => f i+h i) ls = score f ls + score h ls := by
  induction ls with
  | nil => rfl
  | cons i ls ih => simp only [score,ih]; omega

theorem stacked (g : Data n) (x y : Matrix n) (i) :
    own g (add x y) i = own g x i + own g y i := by
  simp only [own,add,Nat.mul_add,plusScore]

theorem member_le {I} (f : I → Nat) (ls : List I) {i} (mem : i ∈ ls) : f i ≤ score f ls := by
  induction ls with
  | nil => contradiction
  | cons j ls ih =>
    rcases List.mem_cons.mp mem with e|h
    · subst j; simp [score] <;> omega
    · have := ih h; simp only [score]; omega

theorem filled_adm {m x : Matrix n} (h : filled m x) : admiss m x :=
  fun i j => Nat.le_of_eq (h i j)

def fill (m k : Matrix n) : Matrix n := fun i j =>
  if i.val < j.val then m i j - k j i else k i j

theorem fill_ok (g : Data n) (m : Matrix n) (sym : ∀ i j, m i j = m j i)
    (diag : ∀ i, m i i = 0) (k : Matrix n) (ok : admiss m k) :
    filled m (fill m k) ∧ ∀ i, own g k i ≤ own g (fill m k) i := by
  constructor
  · intro i j
    have cap := ok i j
    have ss := sym i j
    by_cases ij : i.val < j.val
    · have ji : ¬ j.val < i.val := by omega
      simp [fill,ij,ji]; omega
    by_cases ji : j.val < i.val
    · simp [fill,ij,ji]; omega
    have eq : i = j := Fin.ext (by omega)
    subst j
    have zz := diag i
    simp [fill]; omega
  · intro i
    apply score_mono
    intro j
    apply Nat.mul_le_mul_left
    have := ok i j
    dsimp [fill]; split <;> omega

theorem frontier (g : Data n) :
    ∃ s, filled (add g.m g.m) s ∧ eff g (add g.m g.m) s ∧ ∀ i, own g g.m i ≤ own g s i := by
  let m := add g.m g.m
  let W := fun k : Matrix n => score (own g k) g.verts
  have cap (k : Matrix n) (h : admiss m k) : W k ≤ W m := by
    apply score_mono; intro i; apply score_mono; intro j; apply Nat.mul_le_mul_left
    have := h i j; omega
  have initial : filled m g.m := by intro i j; change _ = g.m i j + g.m i j; rw [g.sym j i]
  let P := fun t => ∃ k, filled m k ∧ (∀ i, own g g.m i ≤ own g k i) ∧ W k = t
  obtain ⟨best,⟨s,hs,hfloor,scoreS⟩,opt⟩ := attained (P:=P) (W m)
    ⟨_,cap _ (filled_adm initial),g.m,initial,(fun _ => Nat.le_refl _),rfl⟩
  refine ⟨s,hs,?_,hfloor⟩
  intro z hz weak i
  apply Nat.le_of_not_gt; intro strict
  have sym (a b) : m a b = m b a := by dsimp [m,add]; rw [g.sym a b]
  have diag (a) : m a a = 0 := by simp [m,add,g.diag]
  obtain ⟨full,better⟩ := fill_ok g m sym diag z hz
  have nonloss j := Nat.le_trans (weak j) (better j)
  have gain := score_strict (u:=own g s) (v:=own g (fill m z)) nonloss
    (Nat.lt_of_lt_of_le strict (better i)) g.verts (g.complete i)
  have lim := opt _ (cap _ (filled_adm full))
    ⟨fill m z,full,(fun j => Nat.le_trans (hfloor j) (nonloss j)),rfl⟩
  change W s < W (fill m z) at gain
  omega

def first (s : Matrix n) : Matrix n := fun i j =>
  if i.val < j.val then s i j / 2 else s i j - s i j / 2
def second (s : Matrix n) : Matrix n := fun i j => s i j - first s i j

theorem rounded (g : Data n) (s : Matrix n) (h : filled (add g.m g.m) s) :
    filled g.m (first s) ∧ filled g.m (second s) ∧ add (first s) (second s) = s ∧
    ∀ i j, first s i j ≤ second s i j + 1 ∧ second s i j ≤ first s i j + 1 := by
  have pair (i j) : first s i j + first s j i = g.m i j ∧
      second s i j + second s j i = g.m i j := by
    have hh := h i j
    simp only [add] at hh
    by_cases ij : i.val < j.val
    · have ji : ¬j.val < i.val := by omega
      simp only [second,first,if_pos ij,if_neg ji]; omega
    by_cases ji : j.val < i.val
    · simp only [second,first,if_neg ij,if_pos ji]; omega
    have eq : i = j := Fin.ext (by omega)
    subst j; have := g.diag i; simp [second,first] <;> omega
  refine ⟨fun i j => (pair i j).1,fun i j => (pair i j).2,?_,?_⟩
  · funext i j; dsimp [add,second,first]; split <;> omega
  · intro i j; dsimp [second,first]; split <;> omega

theorem inherit_eff (g : Data n) (x y : Matrix n) (hy : admiss g.m y)
    (e : eff g (add g.m g.m) (add x y)) : eff g g.m x := by
  intro b hb w i
  have hz : admiss (add g.m g.m) (add b y) := by
    intro j l; have := hb j l; have := hy j l; simp [add]; omega
  have cap := e (add b y) hz (fun j => by simpa only [stacked] using Nat.add_le_add_right (w j) (own g y j)) i
  simp only [stacked] at cap; omega

/- Unassigned endpoint counts can represent goods held by outsiders: only
   counts actually received by an endpoint enter its utility. -/
def Outcome (g : Data n) := {k : Matrix n // admiss g.m k}
def market (g : Data n) : Market (Fin n) (Outcome g) where
  view k i j := if i=j then own g k.val i else g.value i j * k.val j i
  item k i j w := if i=j then ∃ l, 0 < k.val i l ∧ w = g.value i l
    else 0 < k.val j i ∧ w = g.value i j

theorem other_bound (g : Data n) (x : Matrix n) (hx : filled g.m x) (i j) :
    g.value i j*x j i + own g x i ≤ own g g.m i := by
  let f := fun l => g.value i l * x i l
  let z := fun l => g.value i l * x l i
  have identity : own g g.m i = score f g.verts + score z g.verts := by
    rw [← plusScore]; unfold own
    apply congrArg (fun fn => score fn g.verts)
    funext l; dsimp [f,z]; rw [← Nat.mul_add,hx i l]
  rw [identity]; have b := member_le z g.verts (g.complete j)
  change z j + score f g.verts ≤ _
  omega

theorem certified_graph (g : Data n) :
    ∃ x y : Outcome g, filled g.m x.val ∧ filled g.m y.val ∧
    (market g).GoodCoin x y ∧ (∀ i, own g g.m i ≤ own g x.val i + own g y.val i) := by
  obtain ⟨s,hs,es,floor⟩ := frontier g
  obtain ⟨xfull,yfull,sum,close⟩ := rounded g s hs
  let x : Outcome g := ⟨first s,filled_adm xfull⟩
  let y : Outcome g := ⟨second s,filled_adm yfull⟩
  have half (i) : own g g.m i ≤ own g x.val i + own g y.val i := by
    rw [← stacked]; exact sum ▸ floor i
  have po (k : Outcome g) (e : eff g g.m k.val) : (market g).PO k := by
    intro z hz i
    simp only [market,if_pos rfl,if_true]
    apply e z.val z.property _ i
    intro j; simpa [market] using hz j
  have ef (u v : Outcome g) (hu : filled g.m u.val) (hv : filled g.m v.val)
      (hh : ∀ i, own g g.m i ≤ own g u.val i + own g v.val i)
      (near : ∀ i j, v.val i j ≤ u.val i j+1) : (market g).EFX u := by
    intro i j w hw _
    by_cases same : i=j
    · subst j; omega
    simp [market,same] at hw ⊢
    have bound := other_bound g v.val hv i j
    have a := hu i j; have b := hv i j
    have delta : u.val j i ≤ v.val j i + 1 := by have := near i j; omega
    have d := Nat.mul_le_mul_left (g.value i j) delta
    simp only [Nat.mul_add,Nat.mul_one] at d
    have := hh i
    omega
  have hh' (i) : own g g.m i ≤ own g y.val i + own g x.val i := by rw [Nat.add_comm]; exact half i
  have rev : add y.val x.val = s := by funext i j; simpa [add,Nat.add_comm] using congrFun (congrFun sum i) j
  refine ⟨x,y,xfull,yfull,⟨?_,ef x y xfull yfull half (fun i j => (close i j).2),
    ef y x yfull xfull hh' (fun i j => (close i j).1),po x (inherit_eff g _ _ y.property (sum ▸ es)),
    po y (inherit_eff g _ _ x.property (rev ▸ es))⟩,half⟩
  intro i j; by_cases same : i=j
  · subst j; exact Nat.le_refl _
  · simp only [market,if_neg same,if_pos rfl,if_true]
    have := other_bound g x.val xfull i j
    have := other_bound g y.val yfull i j
    have := half i
    change g.value i j*x.val j i + g.value i j*y.val j i ≤ own g x.val i + own g y.val i
    omega

theorem with_branches (g : Data n) {b} (t : Branches (Fin n) b) :
    Certified (extended (market g) t) (extShare (own g g.m) t) := by
  obtain ⟨x,y,_,_,coin,half⟩ := certified_graph g
  exact graft (market g) _ ⟨x,y,coin,fun i => by simpa [market] using half i⟩ t

#print axioms certified_graph
#print axioms with_branches
end GeneralGraph


namespace StarReduction
open MixedCycle GeneralGraph
variable {I : Type}

def leaves (w k : I → Nat) (ls : List I) := score (fun i => 2*w i*k i) ls
def center (w k : I → Nat) (ls : List I) (t r : Nat) :=
  t*r + score (fun i => w i*(2-k i)) ls
def picked (w : I → Nat) (sel : I → Bool) (ls : List I) :=
  score (fun i => if sel i then w i else 0) ls
def yesStar (w : I → Nat) (ls : List I) (t : Nat) :=
  ∃ (r : Nat) (k : I → Nat), r ≤ 2 ∧ (∀ i, k i ≤ 2 ∧ 2*w i ≤ 2*w i*k i) ∧
    t + score w ls ≤ center w k ls t r ∧
    3*(t + score w ls) ≤ center w k ls t r + leaves w k ls

theorem counts (w k : I → Nat) (sel : I → Bool)
    (h : ∀ i, k i = if sel i then 2 else 1) (ls : List I) :
    score (fun i => w i*(2-k i)) ls + picked w sel ls = score w ls ∧
    leaves w k ls = 2*score w ls + 2*picked w sel ls := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ls ih =>
    rcases ih with ⟨p,q⟩
    change score _ ls + score _ ls = score w ls at p
    unfold leaves picked at q ⊢
    cases e : sel i <;> simp only [score,h i,e,Bool.false_eq_true,if_false,if_true,
      Nat.reduceSub,Nat.mul_one,Nat.mul_zero] <;> omega

theorem subset_sum_iff (w : I → Nat) (positive : ∀ i, 0 < w i) (ls : List I) (t : Nat) :
    (∃ sel : I → Bool, picked w sel ls = t) ↔ yesStar w ls t := by
  constructor
  · rintro ⟨sel,he⟩
    let k i := if sel i then 2 else 1
    obtain ⟨h1,h2⟩ := counts w k sel (fun _ => rfl) ls
    refine ⟨2,k,by decide,?_,?_,?_⟩
    · intro i; cases e : sel i <;> simp [k,e] <;> omega
    · unfold center; omega
    · unfold center; omega
  · rintro ⟨r,k,hr,hk,hc,hw⟩
    let sel i := decide (k i = 2)
    have e (i) : k i = if sel i then 2 else 1 := by
      have h := hk i; have pos := positive i
      by_cases hz : k i = 0
      · simp [hz] at h; omega
      · by_cases two : k i = 2 <;> simp [sel,two] <;> omega
    obtain ⟨h1,h2⟩ := counts w k sel e ls
    have lim := Nat.mul_le_mul_left t hr
    unfold center at hc hw
    exact ⟨sel,by omega⟩

#print axioms subset_sum_iff
end StarReduction


namespace GeneralGraph
open FairForest OneCycle
variable {n : Nat} (g : Data n)
def completeOutcome : {b : Nat} → (t : Branches (Fin n) b) → ExtendedPlan (Outcome g) t → Prop
  | _, .bare, x => filled g.m x.val
  | _, .leaf t _ _, x => completeOutcome t x.1

/- Core outsiders yield a suballocation (any unused endpoint counts).
   For each grafted edge record an arbitrary recipient for each good. -/
def RawBranch (T : Type) : {b : Nat} → Branches (Fin n) b → Type
  | _, .bare => Outcome g
  | _, .leaf t _ gs => RawBranch T t × Recipients T gs

def rawOwn {T} : {b : Nat} → (t : Branches (Fin n) b) → RawBranch g T t →
    (T → Option (Expanded (Fin n) b)) → Expanded (Fin n) b → Nat
  | _, .bare, x, _, i => own g x.val i
  | _, .leaf t p gs, x, loc, i => diag (rawOwn t x.1 (fun r => oldLoc (loc r))) i +
      diag (actualEdge gs x.2 (fun r => (loc r).bind (bridgeRole p))) (bridgeRole p i)

def repair {T} : {b : Nat} → (t : Branches (Fin n) b) → RawBranch g T t →
    (T → Option (Expanded (Fin n) b)) → ExtendedPlan (Outcome g) t
  | _, .bare, x, _ => x
  | _, .leaf t p gs, x, loc => (repair t x.1 (fun r => oldLoc (loc r)),
      localPlan gs x.2 (fun r => (loc r).bind (bridgeRole p)))

theorem repair_bound {T} {b} (t : Branches (Fin n) b) (z : RawBranch g T t) (loc) (i) :
    rawOwn g t z loc i ≤ (extended (market g) t).view (repair g t z loc) i i := by
  induction t with
  | bare => simp [rawOwn,extended,market,repair]
  | leaf t p gs ih =>
    let fo := fun r => oldLoc (loc r)
    let fe := fun r => (loc r).bind (bridgeRole p)
    have hb := repair_edge gs z.2 fe
    cases i with
    | none => simpa [rawOwn,repair,extended,attach,bridgeRole,diag,liftV,edge,fe] using hb false
    | some i =>
      have ho := ih z.1 fo i
      by_cases eq : i = p
      · subst i
        simpa [rawOwn,repair,extended,attach,bridgeRole,diag,liftV,edge,fe,fo]
          using Nat.add_le_add ho (hb true)
      · simpa [rawOwn,repair,extended,attach,bridgeRole,diag,liftV,edge,fo,eq] using ho

def FullPO {b} (t : Branches (Fin n) b) (a : ExtendedPlan (Outcome g) t) :=
  ∀ z : RawBranch g (Expanded (Fin n) b) t,
    (∀ i, (extended (market g) t).view a i i ≤ rawOwn g t z some i) →
    ∀ i, rawOwn g t z some i ≤ (extended (market g) t).view a i i

theorem graft_complete {b} (t : Branches (Fin n) b) :
    ∃ x y, completeOutcome g t x ∧ completeOutcome g t y ∧
    (extended (market g) t).GoodCoin x y ∧
    (∀ i, extShare (own g g.m) t i ≤ (extended (market g) t).view x i i +
      (extended (market g) t).view y i i) := by
  induction t with
  | bare =>
    obtain ⟨x,y,hx,hy,hc,hh⟩ := certified_graph g
    exact ⟨x,y,hx,hy,hc,fun i => by simpa [extended,market] using hh i⟩
  | leaf t p gs ih =>
    obtain ⟨x,y,hx,hy,hc,hh⟩ := ih
    obtain ⟨a,b,he⟩ := two_person gs
    refine ⟨(x,a),(y,b),hx,hy,glue_coin _ _ p hc he,?_⟩
    have cap := edge_half _ he.1
    intro i
    cases i with
    | none => simpa [extShare,extended,attach,diag,liftV,bridgeRole,edge] using cap false
    | some i =>
      have old := hh i
      by_cases e : i = p
      · subst i; have h := cap true
        simp [extShare,extended,attach,diag,liftV,bridgeRole,edge]; omega
      · simpa [extShare,extended,attach,diag,liftV,bridgeRole,edge,e] using old

theorem main {b} (t : Branches (Fin n) b) :
    ∃ x y, completeOutcome g t x ∧ completeOutcome g t y ∧
    (extended (market g) t).GoodCoin x y ∧ FullPO g t x ∧ FullPO g t y ∧
    (∀ i, extShare (own g g.m) t i ≤ (extended (market g) t).view x i i +
      (extended (market g) t).view y i i) := by
  obtain ⟨x,y,fx,fy,h,half⟩ := graft_complete g t
  have full (a) (ha : (extended (market g) t).PO a) : FullPO g t a := by
    intro z hz i
    have rb := repair_bound g t z some
    exact Nat.le_trans (rb i) (ha _ (fun j => Nat.le_trans (hz j) (rb j)) i)
  exact ⟨x,y,fx,fy,h,full x h.2.2.2.1,full y h.2.2.2.2,half⟩

#print axioms main
end GeneralGraph


namespace BinReduction
open MixedCycle GeneralGraph
variable {I J : Type}
def demand (w : I → Nat) (is : List I) (s : I → J → Bool) (j : J) :=
  score (fun i => if s i j then w i else 0) is
def used (js : List J) (s : I → J → Bool) (i : I) :=
  score (fun j => if s i j then 1 else 0) js
def cover (w : I → Nat) (is : List I) (js : List J) (B : Nat) :=
  ∃ s : I → J → Bool, (∀ i, used js s i ≤ 1) ∧ ∀ j, B ≤ demand w is s j

theorem sumBound {K} (f : K → Nat) (ls : List K) (v : Nat) (h : ∀ i, f i ≤ v) :
    score f ls ≤ ls.length*v := by
  induction ls with
  | nil => simp [score]
  | cons i ls ih => simpa only [score,List.length_cons,Nat.succ_mul] using
      (show f i + score f ls ≤ ls.length*v+v by have := h i; omega)

theorem timesSum {K} (ls : List K) (a : Nat) (f : K → Nat) :
    score (fun i => a*f i) ls = a*score f ls := by
  induction ls with
  | nil => simp [score]
  | cons i ls ih => simp [score,ih,Nat.mul_add]

theorem strictCap {K} (ls : List K) (all : ∀ i, i ∈ ls) (r : K → Nat)
    (h : ∀ i, r i ≤ 2) (U : Nat) (noise : Nat) (bound : noise ≤ U)
    (hit : ls.length*2*(U+1) ≤ (score r ls)*(U+1)+noise) (j : K) : r j = 2 := by
  by_cases e : r j = 2
  · exact e
  · have lt : r j < 2 := by have := h j; omega
    have ltSum := score_strict (u:=r) (v:=fun _ => 2) h lt ls (all j)
    have lim := sumBound (fun _ : K => 2) ls 2 (fun _ => Nat.le_refl _)
    have inc := Nat.mul_le_mul_right (U+1) (show (score r ls)+1 ≤ ls.length*2 by omega)
    rw [Nat.succ_mul] at inc
    omega

def row (k : I → J → Nat) (js : List J) (i : I) := score (fun j => 2-k i j) js
def col (w : I → Nat) (l : I → J → Nat) (is : List I) (j : J) := score (fun i => w i*l i j) is
def noise (w : I → Nat) (is : List I) (js : List J) (B : Nat) (k l : I → J → Nat)
    (r : J → Nat) :=
  score (fun i => 2 + row k js i) is +
  score (fun i => score (fun j => 2*k i j + (2-l i j)) js) is +
  score (fun j => col w l is j + B*(2-r j)) js
/- Funding leaves have value zero, so their two units can always go to
   the item. U bounds all non-bonus welfare even without reservations. -/
def ceilingW (w : I → Nat) (is : List I) (js : List J) (B : Nat) :=
  is.length*(2+js.length*2) + is.length*(js.length*6) +
  js.length*(2*score w is+2*B)

theorem noise_le (w : I → Nat) (is : List I) (js : List J) (B : Nat) (k l : I → J → Nat)
    (r : J → Nat) (hk : ∀ i j, k i j ≤ 2) (hl : ∀ i j, l i j ≤ 2) :
    noise w is js B k l r ≤ ceilingW w is js B := by
  have x := sumBound (fun i => 2+row k js i) is (2+js.length*2) (fun i =>
    Nat.add_le_add_left (sumBound _ js 2 (fun j => Nat.sub_le 2 (k i j))) 2)
  have y := sumBound (fun i => score (fun j => 2*k i j+(2-l i j)) js) is (js.length*6)
    (fun i => sumBound _ js 6 (fun j => by have := hk i j; omega))
  have z := sumBound (fun j => col w l is j + B*(2-r j)) js (2*score w is+2*B) (by
    intro j
    have cap := score_mono (u:=fun i => w i*l i j) (v:=fun i => 2*w i) (fun i => by
      simpa only [Nat.mul_comm (w i) 2] using Nat.mul_le_mul_left (w i) (hl i j)) is
    rw [timesSum] at cap
    have d := Nat.mul_le_mul_left B (Nat.sub_le 2 (r j))
    rw [Nat.mul_comm B 2] at d
    exact Nat.add_le_add cap d)
  unfold noise ceilingW; omega

def yesGraph (w : I → Nat) (is : List I) (js : List J) (B : Nat) :=
  ∃ (k l : I → J → Nat) (r : J → Nat),
    (∀ i j, k i j ≤ 2 ∧ l i j ≤ 2 ∧ l i j+1 ≤ 2*k i j) ∧
    (∀ i, js.length+1 ≤ 2+row k js i) ∧
    (∀ j, 1 ≤ r j ∧ r j ≤ 2 ∧ score w is+B ≤ col w l is j+B*(2-r j)) ∧
    js.length*2*(ceilingW w is js B+1) ≤ score r js*(ceilingW w is js B+1)+noise w is js B k l r

def chooseCount (s : I → J → Bool) (i : I) (j : J) := if s i j then 2 else 1

theorem encodedRow (s : I → J → Bool) (js : List J) (i) :
    row (chooseCount s) js i + used js s i = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold row used at *
    simp only [chooseCount] at ih
    cases h : s i j <;> simp [score,chooseCount,h] <;> omega

theorem encodedCol (w : I → Nat) (s : I → J → Bool) (is : List I) (j) :
    col w (chooseCount s) is j = score w is + demand w is s j := by
  induction is with
  | nil => simp [col,score,demand]
  | cons i is ih =>
    unfold col demand at *
    simp only [chooseCount] at ih
    cases h : s i j <;> simp [score,chooseCount,h] <;> omega

theorem constTwo (js : List J) : score (fun _ => 2) js = js.length*2 := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [score,ih]; omega

theorem bin_cover_iff (w : I → Nat) (is : List I) (js : List J) (all : ∀ j, j ∈ js) (B : Nat) :
    cover w is js B ↔ yesGraph w is js B := by
  constructor
  · rintro ⟨s,hrow,hcol⟩
    refine ⟨chooseCount s,chooseCount s,fun _ => 2,?_,?_,?_,?_⟩
    · intro i j; cases h : s i j <;> simp [chooseCount,h]
    · intro i; have := encodedRow s js i; have := hrow i; omega
    · intro j; have := encodedCol w s is j; have := hcol j; simp; omega
    · rw [constTwo]; omega
  · rintro ⟨k,l,r,hlink,hrow,hbin,threshold⟩
    have nb := noise_le w is js B k l r (fun i j => (hlink i j).1) (fun i j => (hlink i j).2.1)
    have full := strictCap js all r (fun j => (hbin j).2.1) _ _ nb threshold
    let s i j := decide (k i j = 2)
    have rep : k = chooseCount s := by
      funext i j
      have z := hlink i j
      by_cases e : k i j = 2 <;> simp [chooseCount,s,e] <;> omega
    refine ⟨s,?_,?_⟩
    · intro i; have eq := encodedRow s js i; have h := hrow i; rw [rep] at h; omega
    · intro j
      have h := (hbin j).2.2
      rw [full j] at h; simp at h
      have cap := score_mono (u:=fun i => w i*l i j) (v:=fun i => w i*k i j)
        (fun i => Nat.mul_le_mul_left _ (by have := hlink i j; omega)) is
      change col w l is j ≤ col w k is j at cap
      rw [rep,encodedCol] at cap; omega

#print axioms bin_cover_iff
end BinReduction

