import ThreeUnitRoots

namespace EquilateralChord.ZeroRootBlocks
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction FixedRootTables
open ThreeUnitRoots
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

theorem phase_pow_unit (w : A) (N j : Nat) (hN : 1<N) (h : w^N=1) :
    w^j*(w^(N-1))^j=1 := by
  rw [pow_power,←Semiring.pow_add,show j+(N-1)*j=N*j by
    have e : N = (N-1)+1 := by omega
    conv => rhs; rw [e,Nat.add_mul,Nat.one_mul]
    omega,←pow_power,h,Semiring.one_pow]

theorem conjugate_zero (w : A) (N : Nat) (hN : 1<N) (h : w^N=1)
    (hInt : ∀ c : Int,c≠0→(c:A)≠0)
    (dom : ∀ a b : A,a*b=0→a=0∨b=0)
    (L : List Nat) (bnd : ∀ j∈L,j<N) (zero : sumR L (fun j=>w^j)=0) :
    sumR L (fun j=>(w^(N-1))^j)=0 := by
  have co : Nat.Coprime (N-1) N := by
    change Nat.gcd (N-1) N=1
    conv => lhs; arg 2; rw [show N=1+(N-1) by omega]
    simp
  have z := coprime_root_transfer w N (by omega) h hInt dom (N-1) (by omega) co
    (coefficientsOf L) ?_
  · obtain ⟨B,bound,zero'⟩ := z
    have large : ∀ j∈L, j<max B N := fun j hj=>Nat.lt_of_lt_of_le (bnd j hj) (Nat.le_max_right _ _)
    rw [←horner_coefficientsOf (w^(N-1)) L (max B N) large,
      horner_pad (w^(N-1)) (coefficientsOf L) B (max B N) bound (Nat.le_max_left _ _)]
    exact zero'
  · exact ⟨N, coefficientsOf_upper L N bnd, by rw [horner_coefficientsOf w L N bnd]; exact zero⟩


theorem power_equal_imp_dvd_gap (w : A) (N a b : Nat) (hN : 1<N)
    (root : IsExactRoot w N) (hab : a≤b) (eq : w^a=w^b) : N∣b-a := by
  apply (root_eq_one_iff w N (b-a) (by omega) root).mp
  have e : w^b=w^a*w^(b-a) := by
    rw [←Semiring.pow_add,Nat.add_sub_of_le hab]
  have k := congrArg (fun x : A => x*(w^(N-1))^a) (eq.trans e)
  have u := phase_pow_unit w N a hN root.1
  grind

theorem opposite_gap (w : A) (M a b : Nat) (hM : 0<M)
    (root : IsExactRoot w (M*2)) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (hab : a≤b) (hgap : b-a<2*M) (zero : w^a+w^b=0) : b-a=M := by
  have half := half_root_neg w M hM root dom
  have eq : w^(a+M)=w^b := by rw [Semiring.pow_add,half]; grind
  rcases Nat.le_total (a+M) b with hh|hh
  · have dvd := power_equal_imp_dvd_gap w (M*2) (a+M) b (by omega) root hh eq
    have z : b-(a+M)=0 := Nat.eq_zero_of_dvd_of_lt dvd (by omega)
    omega
  · have dvd := power_equal_imp_dvd_gap w (M*2) b (a+M) (by omega) root hh eq.symm
    have z : a+M-b=0 := Nat.eq_zero_of_dvd_of_lt dvd (by omega)
    omega

theorem ordered_three_gap (w : A) (M a b : Nat) (hM : 0<M)
    (root : IsExactRoot w (3*M)) (hab : a≤b) (hgap : b-a<3*M)
    (distinct : w^a≠w^b) (eq : (w^a)^3=(w^b)^3) :
    b-a=M ∨ b-a=2*M := by
  rw [pow_power,pow_power] at eq
  have D := power_equal_imp_dvd_gap w (3*M) (a*3) (b*3) (by omega)
    root (by omega) eq
  have e : b*3-a*3=3*(b-a) := by omega
  rw [e] at D
  have dc : M∣b-a := Nat.dvd_of_mul_dvd_mul_left (by decide) D
  obtain ⟨i,hi⟩ := dc
  have i0 : i≠0 := by
    intro ii
    simp [ii] at hi
    exact distinct (congrArg (fun j=>w^j) (by omega))
  have i3 : i<3 := by
    by_cases h : i<3
    · exact h
    · have hhh := Nat.mul_le_mul_left M (show 3≤i by omega)
      omega
  have H : i=1∨i=2 := by omega
  rcases H with rfl|rfl <;> omega

theorem zero_three_spacing (w : A) (M a b c : Nat) (hM : 0<M)
    (root : IsExactRoot w (3*M))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0)
    (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (hab : a≤b) (bnd : a<3*M ∧ b<3*M ∧ c<3*M)
    (zero : w^a+w^b+w^c=0) : b-a=M ∨ b-a=2*M := by
  let N := 3*M
  have H : 1<N := by dsimp [N]; omega
  have s : sumR [a,b,c] (fun j=>w^j)=0 := by simp [sumR]; grind
  have s' := conjugate_zero w N H root.1 hInt dom [a,b,c] (by
    intro j hj
    simp at hj
    rcases hj with rfl|rfl|rfl <;> exact (by dsimp [N]; omega)) s
  let v := w^(N-1)
  have zi : v^a+v^b+v^c=0 := by simp [sumR] at s'; dsimp [v]; grind
  have ai : w^a*v^a=1 := phase_pow_unit w N a H root.1
  have bi : w^b*v^b=1 := phase_pow_unit w N b H root.1
  have ci : w^c*v^c=1 := phase_pow_unit w N c H root.1
  apply ordered_three_gap w M a b hM root hab (by omega)
  · exact three_unit_zero_distinct _ _ _ _ _ _ ai bi ci zero zi
      (by have e := hInt 1 (by decide); grind) (by have e := hInt 3 (by decide); grind) dom
  · exact (three_unit_zero_pair _ _ _ _ _ _ ai bi ci zero zi).2

end EquilateralChord.ZeroRootBlocks
