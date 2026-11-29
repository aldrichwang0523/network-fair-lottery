import OneCycle
namespace MixedCycle
open OneCycle FairForest
variable {V : Type} [DecidableEq V]

def score (u : V → Nat) : List V → Nat
  | [] => 0
  | i :: rest => u i + score u rest

theorem score_mono {u v : V → Nat} (h : ∀ i, u i ≤ v i) (ls : List V) :
    score u ls ≤ score v ls := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons i ls ih => exact Nat.add_le_add (h i) ih

theorem score_strict {u v : V → Nat} (h : ∀ i, u i ≤ v i) {i}
    (strict : u i < v i) (ls : List V) (mem : i ∈ ls) : score u ls < score v ls := by
  induction ls with
  | nil => contradiction
  | cons j ls ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · subst j; have := score_mono (u:=u) (v:=v) h ls; simp only [score]; omega
    · have := ih tail; have := h j; simp only [score]; omega

theorem efficient_seed (c : Ring V) (A B m : V → Nat) (ls : List V) (all : ∀ i, i ∈ ls)
    (k : V → Nat) (fk : feasible m k) :
    ∃ z, feasible m z ∧ efficient c A B m z ∧ ∀ i, U c A B m k i ≤ U c A B m z i := by
  let upper i := A i*m i + B i*m (c.prev i)
  have bound (z) (fz : feasible m z) : score (U c A B m z) ls ≤ score upper ls := by
    apply score_mono; intro i
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (fz i)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  let P := fun t => ∃ z, feasible m z ∧ (∀ i, U c A B m k i ≤ U c A B m z i) ∧
      score (U c A B m z) ls = t
  obtain ⟨best,⟨z,fz,hz,sz⟩,optimal⟩ := attained (P := P) (score upper ls)
    ⟨_,bound k fk,k,fk,(fun _ => Nat.le_refl _),rfl⟩
  refine ⟨z,fz,?_,hz⟩
  intro t ft weak i
  apply Nat.le_of_not_gt
  intro strict
  have improve := score_strict (u:=U c A B m z) (v:=U c A B m t) weak strict ls (all i)
  have cap := optimal _ (bound t ft) ⟨t,ft,(fun j => Nat.le_trans (hz j) (weak j)),rfl⟩
  omega

def twice (m : V → Nat) := fun i => m i + m i
theorem stack (c : Ring V) (A B m x y : V → Nat) (fx : feasible m x) (fy : feasible m y) (i) :
    U c A B (twice m) (fun j => x j + y j) i = U c A B m x i + U c A B m y i := by
  have eq : twice m (c.prev i) - (x (c.prev i) + y (c.prev i)) =
      (m (c.prev i)-x (c.prev i))+(m (c.prev i)-y (c.prev i)) := by
    have := fx (c.prev i); have := fy (c.prev i); simp [twice]; omega
  simp only [U,eq,Nat.mul_add]; omega

theorem state_po (c : Ring V) (A B m x y : V → Nat) (fx : feasible m x) (fy : feasible m y)
    (opt : efficient c A B (twice m) (fun j => x j + y j)) :
    efficient c A B m x := by
  intro z fz weak i
  have admiss : feasible (twice m) (fun j => z j + y j) :=
    fun j => Nat.add_le_add (fz j) (fy j)
  have w (j) : U c A B (twice m) (fun t => x t + y t) j ≤
      U c A B (twice m) (fun t => z t + y t) j := by
    rw [stack _ _ _ _ _ _ fx fy,stack _ _ _ _ _ _ fz fy]
    exact Nat.add_le_add_right (weak j) _
  have cap := opt _ admiss w i
  rw [stack _ _ _ _ _ _ fx fy,stack _ _ _ _ _ _ fz fy] at cap
  omega

/- The value of all goods outside the shared edge bounds the other state's
   outside-edge utility. Only the count discrepancy on the shared edge enters. -/
theorem close_state (c : Ring V) (A B m x y : V → Nat) (fy : feasible m y)
    (closeL : ∀ i, y i ≤ x i + 1) (closeR : ∀ i, x i ≤ y i + 1)
    (half : ∀ i, A i*m i + B i*m (c.prev i) ≤ U c A B m x i + U c A B m y i) :
    deletion c A B m x := by
  intro i
  have w := half i
  have bound := Nat.mul_le_mul_left (B i) (Nat.sub_le (m (c.prev i)) (y (c.prev i)))
  have near := Nat.mul_le_mul_left (A i) (closeL i)
  have cap := Nat.mul_le_mul_left (A i) (fy i)
  have near' := Nat.mul_le_mul_left (B i) (closeR (c.prev i))
  have out : A i*(m i - x i) + A i*x i ≤ A i*m i ∨ m i ≤ x i := by
    by_cases le : x i ≤ m i
    · left; rw [← Nat.mul_add,Nat.sub_add_cancel le]
      exact Nat.le_refl _
    · right; omega
  have inc : B i*(m (c.prev i) - y (c.prev i)) + B i*y (c.prev i) = B i*m (c.prev i) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (fy _)]
  simp only [Nat.mul_add,Nat.mul_one] at near near'
  change A i * m i + B i*m (c.prev i) ≤ U c A B m x i +
      (A i*y i + B i*(m (c.prev i)-y (c.prev i))) at w
  constructor
  · rcases out with h|h
    · omega
    · rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]; exact Nat.zero_le _
  · omega

theorem mixed_counts (c : Ring V) (A B m : V → Nat) (ls : List V) (all : ∀ i, i ∈ ls) :
    ∃ a b, feasible m a ∧ feasible m b ∧ deletion c A B m a ∧ deletion c A B m b ∧
      efficient c A B m a ∧ efficient c A B m b ∧
      (∀ i, A i*m i + B i*m (c.prev i) ≤ U c A B m a i + U c A B m b i) := by
  have seed : feasible (twice m) m := fun i => by simp [twice] <;> omega
  obtain ⟨s,fs,po,part⟩ := efficient_seed c A B (twice m) ls all m seed
  let x i := s i / 2
  let y i := s i - x i
  have cap (i) := fs i
  simp only [twice] at cap
  have fx : feasible m x := by intro i; have := cap i; dsimp [x]; omega
  have fy : feasible m y := by intro i; have := cap i; dsimp [x,y]; omega
  have sum : (fun i => x i+y i) = s := by funext i; dsimp [x,y]; omega
  have rev : (fun i => y i+x i) = s := by simpa only [Nat.add_comm] using sum
  have half (i) := part i
  have h (i) : A i*m i + B i*m (c.prev i) ≤ U c A B m x i + U c A B m y i := by
    rw [← stack _ _ _ _ _ _ fx fy, sum]
    simpa [U,twice] using half i
  have h' (i) : A i*m i + B i*m (c.prev i) ≤ U c A B m y i + U c A B m x i := by
    rw [Nat.add_comm (U c A B m y i)]; exact h i
  have xy (i) : x i ≤ y i+1 := by dsimp [x,y]; omega
  have yx (i) : y i ≤ x i+1 := by dsimp [x,y]; omega
  exact ⟨x,y,fx,fy,close_state c A B m x y fy yx xy h,
    close_state c A B m y x fx xy yx h',state_po c A B m x y fx fy (sum ▸ po),
    state_po c A B m y x fy fx (rev ▸ po),h⟩

theorem product_counterexample (x y z : Nat) (fx : x ≤ 2) (fy : y ≤ 2) (fz : z ≤ 2)
    (u0 : 4 ≤ 3*x + (2-z)) (u1 : 3 ≤ y+2*(2-x)) (u2 : 3 ≤ z+2*(2-y)) :
    x=1 ∧ y=1 ∧ z=1 := by omega
end MixedCycle


namespace MixedCycle
open FairForest OneCycle
variable {V : Type} [DecidableEq V]

theorem mixed_full (c : Ring V) (A B m : V → Nat) (ls : List V) (all : ∀ i, i ∈ ls) :
    Certified (marketC c (economy c A B m)) (share c (economy c A B m)) := by
  obtain ⟨a,b,fa,fb,ea,eb,pa,pb,hh⟩ := mixed_counts c A B m ls all
  let x := allocate c A B m a
  let y := allocate c A B m b
  have half (i) : share c (economy c A B m) i ≤ own c _ x i + own c _ y i := by
    simpa [share,economy,copiesTotal,price,c.np,readU,x,y,realize _ _ _ _ _ fa,realize _ _ _ _ _ fb] using hh i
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

theorem mixed_unicyclic (c : Ring V) (A B m : V → Nat) (ls : List V) (all : ∀ i, i ∈ ls)
    {n} (t : Branches V n) :
    ∃ a b, (extended (marketC c (economy c A B m)) t).GoodCoin a b ∧
    Unrestricted c (economy c A B m) t a ∧ Unrestricted c (economy c A B m) t b ∧
    (∀ i, extShare (share c (economy c A B m)) t i ≤
      (extended (marketC c (economy c A B m)) t).view a i i +
      (extended (marketC c (economy c A B m)) t).view b i i) :=
  graft_full c _ (mixed_full c A B m ls all) t

#print axioms mixed_full
#print axioms mixed_unicyclic
#print axioms product_counterexample
end MixedCycle
