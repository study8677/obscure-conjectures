import AWGNGeneralPhysicalOppositeBranch
import AWGNFourRaySignedOrientation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec CoordinateIndependent)
open PlanarAux (Point score)

def general_fixedTailVector {m : Nat} (a : Point) (i : Fin (m+2)) : R :=
  Fin.addCases (motive:=fun _=>R) (fun _ : Fin m=>0) (oppositeCoeff a.x a.y) i

theorem general_normal_point_fixed_tail {m : Nat} (a : Point) : arbitraryOppositePoint (general_fixedTailVector (m:=m) a)=a := by
  cases a
  change Point.mk
    (Fin.addCases (motive:=fun _=>R) (fun _ : Fin m=>0) (oppositeCoeff _ _) (Fin.natAdd m (0:Fin 2)))
    (Fin.addCases (motive:=fun _=>R) (fun _ : Fin m=>0) (oppositeCoeff _ _) (Fin.natAdd m (1:Fin 2)))=_
  rw [Fin.addCases_right,Fin.addCases_right]
  rfl

theorem general_normal_point_head_recovers {m : Nat} (x : Fin (m+2)→R)
    (h : ∀ j : Fin m,x (Fin.castAdd 2 j)=0) :
    x=general_fixedTailVector (arbitraryOppositePoint x) := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa [general_fixedTailVector] using h j
  · unfold general_fixedTailVector
    rw [Fin.addCases_right]
    have E : j=0 ∨ j=1 := by omega
    rcases E with E|E <;> subst j <;> rfl

theorem general_fixed_tail_dot {m : Nat} (a b : Point) : dot (general_fixedTailVector (m:=m) a) (general_fixedTailVector b)=score a b := by
  rw [arbitrary_opposite_point_score (fun i=>by simp [general_fixedTailVector]),general_normal_point_fixed_tail,general_normal_point_fixed_tail]

theorem general_normal_rotate_canonical_limits {m : Nat} (V : Nat→Fin m→Fin (m+2)→R)
    (h : ∀ t,TrivialKernel (normalHead (V t)))
    (ha : ∀ i j,RealConverges (fun t=>V t i j) (basisVec (Fin.castAdd 2 i) j))
    (a : Point) :
    (∀ j,RealConverges (fun t=>normalRotateE (normalGraphX (V t) (h t)) (normalGraphY (V t) (h t))
      a.x a.y j) (general_fixedTailVector a j)) ∧
    (∀ j,RealConverges (fun t=>normalRotateF (normalGraphX (V t) (h t)) (normalGraphY (V t) (h t))
      a.x a.y j) (general_fixedTailVector ⟨-a.y,a.x⟩ j)) := by
  let x := general_fixedTailVector (m:=m) ⟨1,0⟩
  let y := general_fixedTailVector (m:=m) ⟨0,1⟩
  have hx : (fun j : Fin (m+2)=>Fin.addCases (motive:=fun _=>R)
      (fun _ : Fin m=>0) (basisVec (0:Fin 2)) j)=x := by
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [x,general_fixedTailVector]
    · unfold x general_fixedTailVector
      rw [Fin.addCases_right,Fin.addCases_right]
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i <;> simp [basisVec,oppositeCoeff] <;> rfl
  have hy : (fun j : Fin (m+2)=>Fin.addCases (motive:=fun _=>R)
      (fun _ : Fin m=>0) (basisVec (1:Fin 2)) j)=y := by
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [y,general_fixedTailVector]
    · unfold y general_fixedTailVector
      rw [Fin.addCases_right,Fin.addCases_right]
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i <;> simp [basisVec,oppositeCoeff] <;> rfl
  have ⟨X0,Y0⟩ := normal_orthogonal_frame_tends_fixed_axes V ha h
  have Xl j : RealConverges (fun t=>normalGraphX (V t) (h t) j) (x j) := by
    have Y := X0 j
    rwa [congrFun hx j] at Y
  have Yl j : RealConverges (fun t=>normalGraphY (V t) (h t) j) (y j) := by
    have Y := Y0 j
    rwa [congrFun hy j] at Y
  have ex : dot x x=1 := by dsimp [x]; rw [general_fixed_tail_dot];unfold score;grind
  have ey : dot y y=1 := by dsimp [y]; rw [general_fixed_tail_dot];unfold score;grind
  have tail (b : Point) (i : Fin 2) : general_fixedTailVector b (Fin.natAdd m i)=oppositeCoeff b.x b.y i := by
    unfold general_fixedTailVector
    rw [Fin.addCases_right]
  have M p q (j : Fin (m+2)) : vectorMix x y p q j=general_fixedTailVector ⟨p,q⟩ j := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [x,y,vectorMix,general_fixedTailVector,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
    · unfold vectorMix x y
      rw [tail,tail,tail]
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i
      · change p*1+q*0=p
        grind
      · change p*0+q*1=q
        grind
  exact ⟨fun j=>by simpa only [M] using normal_rotate_e_limit _ _ x y _ _ Xl Yl j,
    fun j=>by simpa only [M] using normal_rotate_f_limit _ _ x y _ _ Xl Yl ex ey j⟩

theorem general_signed_perp_fixed_tail {m : Nat} (ρ : R) (a : Point) (j : Fin (m+2)) :
    ρ*general_fixedTailVector ⟨-a.y,a.x⟩ j=general_fixedTailVector (signedPerpPoint ρ a) j := by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · simp [general_fixedTailVector,AwgnFieldToolkit.mul_zero]
  · unfold general_fixedTailVector
    rw [Fin.addCases_right,Fin.addCases_right]
    have E : i=0 ∨ i=1 := by omega
    rcases E with E|E <;> subst i <;> rfl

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
