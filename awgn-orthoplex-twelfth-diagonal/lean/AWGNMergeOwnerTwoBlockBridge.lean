import AWGNMergeOwnedScaleTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt)

set_option maxHeartbeats 2700000 in
theorem merged_owned_two_block_bridge {p q a b d : Nat}
    (W : Fin (a+b)→Fin d→R) (hW : CoordinateIndependent W)
    (ha : CoordinateIndependent (fun i : Fin a=>W (Fin.castAdd b i)))
    (hb : CoordinateIndependent (fun i : Fin b=>W (Fin.natAdd a i)))
    (A : Fin p→Fin d→R) (B : Fin q→Fin d→R)
    (oa : Fin a→Fin p) (ob : Fin b→Fin q)
    (θ α : Fin p→R) (γ β : Fin q→R)
    (N : Fin (a+b)→R) (K s lam mu H G k LA LB PA PB c : R)
    (s0 : 0≤s) (H0 : 0≤H) (k0 : 0≤k) (lp : 0<lam) (mp : 0<mu)
    (αp : ∀ i,0<α i) (βp : ∀ j,0<β j) (α1 : finSum α=1) (β1 : finSum β=1)
    (N0 : ∀ j,0≤N j) (cm : c*((a+b:Nat):R)≤1/2)
    (N_A : ∀ i,N (Fin.castAdd b i)≤LA*α (oa i))
    (N_B : ∀ j,N (Fin.natAdd a j)≤LB*β (ob j))
    (M_A : ∀ i,α (oa i)*N (Fin.castAdd b i)≤PA)
    (M_B : ∀ j,β (ob j)*N (Fin.natAdd a j)≤PB)
    (coarse : ∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*N i*N j)
    (cap : ∀ i j,dot (A i) (B j)≤K) :
    let WA := fun i : Fin a=>W (Fin.castAdd b i)
    let WB := fun i : Fin b=>W (Fin.natAdd a i)
    let P := orthogonalResidual WA ha (coordinates A θ)
    let Q := orthogonalResidual WB hb (coordinates B γ)
    let Pre := fun j=>P j+Q j
    let D := K-dot (coordinates A α) (coordinates B β)
    let g := G*(s*s)*D
    let Ma := mu*s*D
    let Mb := lam*s*D
    (0<Ma) → (0<Mb) →
    (∀ i j,realAbs (axisDefect W (Fin.castAdd b i) (Fin.natAdd a j))*
      (α (oa i)*β (ob j))≤g) →
    (∀ i j,realAbs (axisDefect W (Fin.natAdd a j) (Fin.castAdd b i))*
      (α (oa i)*β (ob j))≤g) →
    ((H*(s*s))*PA*LA≤c) → ((H*(s*s))*PB*LB≤c) →
    (∀ i,g*Ma≤c*Mb*(α (oa i)*α (oa i))) → (∀ j,g*Mb≤c*Ma*(β (ob j)*β (ob j))) →
    (∀ i,realAbs (dot Q (WA i))≤k*mu*s*(K-dot (A (oa i)) (coordinates B β))) →
    (∀ j,realAbs (dot P (WB j))≤k*lam*s*(K-dot (B (ob j)) (coordinates A α))) →
    let e := projectionCoefficients W hW Pre
    (∀ i,realAbs (e (Fin.castAdd b i))≤2*k*(Ma/α (oa i))) ∧
    (∀ j,realAbs (e (Fin.natAdd a j))≤2*k*(Mb/β (ob j))) := by
  intro WA WB P Q Pre D g Ma Mb ma mb ab ba sameA sameB crossA crossB DA DB e
  let isA : Fin (a+b)→Bool := Fin.addCases (fun _=>true) (fun _=>false)
  let ω : Fin (a+b)→R := Fin.addCases (fun i=>α (oa i)) (fun j=>β (ob j))
  have rA i : dot P (WA i)=0 := by rw [dot_comm];exact orthogonal_residual_spec _ _ _ _
  have rB j : dot Q (WB j)=0 := by rw [dot_comm];exact orthogonal_residual_spec _ _ _ _
  obtain ⟨ra,rb⟩ := merged_crossed_owned_forcing A B W P Q oa ob α β K k lam mu s
    αp βp α1 β1 k0 s0 (le_of_lt lp) (le_of_lt mp) cap rA rB DA DB
  have up : ∀ i,0<ω i := fun i=>Fin.addCases
    (motive:=fun i=>0<ω i) (fun j=>by simpa only [ω,Fin.addCases_left] using αp (oa j))
    (fun j=>by simpa only [ω,Fin.addCases_right] using βp (ob j)) i
  have Nu : ∀ i,N i≤(if isA i then LA else LB)*ω i := by
    intro i
    exact Fin.addCases (motive:=fun i=>N i≤(if isA i then LA else LB)*ω i)
      (fun i=>by simpa only [isA,ω,Fin.addCases_left,↓reduceIte] using N_A i)
      (fun i=>by simpa only [isA,ω,Fin.addCases_right,Bool.false_eq_true,↓reduceIte] using N_B i) i
  have Nm : ∀ i,ω i*N i≤if isA i then PA else PB := by
    intro i
    exact Fin.addCases (motive:=fun i=>ω i*N i≤if isA i then PA else PB)
      (fun i=>by simpa only [isA,ω,Fin.addCases_left,↓reduceIte] using M_A i)
      (fun i=>by simpa only [isA,ω,Fin.addCases_right,Bool.false_eq_true,↓reduceIte] using M_B i) i
  have sharp : ∀ i j,isA i≠isA j→realAbs (axisDefect W i j)*(ω i*ω j)≤g := by
    intro i j
    refine Fin.addCases (motive:=fun i=>isA i≠isA j→realAbs (axisDefect W i j)*(ω i*ω j)≤g) (fun i=>?_) (fun i=>?_) i
    · refine Fin.addCases (motive:=fun j=>isA (Fin.castAdd b i)≠isA j→realAbs (axisDefect W (Fin.castAdd b i) j)*(ω (Fin.castAdd b i)*ω j)≤g) (fun j nh=>?_) (fun j _=>?_) j
      · exact False.elim (nh (by simp only [isA,Fin.addCases_left]))
      · simpa only [ω,Fin.addCases_left,Fin.addCases_right] using ab i j
    · refine Fin.addCases (motive:=fun j=>isA (Fin.natAdd a i)≠isA j→realAbs (axisDefect W (Fin.natAdd a i) j)*(ω (Fin.natAdd a i)*ω j)≤g) (fun j _=>?_) (fun j nh=>?_) j
      · have H := ba j i
        simp only [ω,Fin.addCases_left,Fin.addCases_right]
        have Eq : β (ob i)*α (oa j)=α (oa j)*β (ob i) := by grind only
        rwa [Eq]
      · exact False.elim (nh (by simp only [isA,Fin.addCases_right]))
  have Ac i (h : isA i=true) : g*Ma≤c*Mb*(ω i*ω i) :=
    Fin.addCases (motive:=fun i=>isA i=true→g*Ma≤c*Mb*(ω i*ω i))
      (fun j _=>by simpa only [ω,Fin.addCases_left] using crossA j)
      (fun j H=>by simp only [isA,Fin.addCases_right,Bool.false_eq_true] at H) i h
  have Bc i (h : isA i=false) : g*Mb≤c*Ma*(ω i*ω i) :=
    Fin.addCases (motive:=fun i=>isA i=false→g*Mb≤c*Ma*(ω i*ω i))
      (fun j H=>by simp only [isA,Fin.addCases_left,Bool.true_eq_false] at H)
      (fun j _=>by simpa only [ω,Fin.addCases_right] using crossB j) i h
  have rhs : ∀ i,realAbs (dot Pre (W i))≤k*((if isA i then Ma else Mb)/ω i) := by
    intro i
    exact Fin.addCases (motive:=fun i=>realAbs (dot Pre (W i))≤k*((if isA i then Ma else Mb)/ω i))
      (fun i=>by simpa only [isA,ω,Fin.addCases_left,↓reduceIte] using ra i)
      (fun i=>by simpa only [isA,ω,Fin.addCases_right,Bool.false_eq_true,↓reduceIte] using rb i) i
  have est := merged_owner_two_block_projection W hW Pre isA ω N Ma Mb LA LB PA PB (H*(s*s)) g c k up N0
    ma mb (mul_nonneg H0 (mul_nonneg s0 s0)) cm Nu Nm coarse sharp sameA sameB Ac Bc rhs
  exact ⟨fun i=>by simpa only [isA,ω,Fin.addCases_left,↓reduceIte] using est (Fin.castAdd b i),
    fun j=>by simpa only [isA,ω,Fin.addCases_right,Bool.false_eq_true,↓reduceIte] using est (Fin.natAdd a j)⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
