import AWGNOppositeBalance
import AWGNRotatedFrameCrossAssembly
import AWGNPlanarOppositeClassification

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)
open PlanarAux (Point score perp OppositePlanarRays)

theorem plane_positive_squares (r : R) : 0≤r*r ∧ (r≠0→0<r*r) := by
  by_cases P : 0<r
  · have H := AwgnFieldToolkit.mul_pos P P
    constructor <;> grind
  · by_cases Q : r=0
    · subst r
      constructor <;> grind
    · have H := AwgnFieldToolkit.mul_pos (show 0< -r by grind) (show 0< -r by grind)
      constructor <;> grind

theorem planar_opposite_score_negative (a b u : Point)
    (h : OppositePlanarRays a b) (hu : 0<score u a) : score u b<0 := by
  obtain ⟨p,q,hp,hq,hx,hy⟩ := h
  have E : p*score u a+q*score u b=0 := by
    have A := congrArg (fun k : R=>k*u.x) hx
    have B := congrArg (fun k : R=>k*u.y) hy
    unfold score
    grind
  have H := AwgnFieldToolkit.mul_pos hp hu
  by_cases J : score u b<0
  · exact J
  · have Q := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hq) (show 0≤score u b by grind)
    grind

theorem planar_nonzero_perp_of_orthogonal (a b : Point)
    (ha : 0<score a a) (hb : 0<score b b) (h : score a b=0) : perp a b≠0 := by
  intro k
  have M : score a a*score b b=score a b*score a b+perp a b*perp a b := by unfold score perp;grind
  rw [h,k] at M
  have H := AwgnFieldToolkit.mul_pos ha hb
  grind

def fixedTailVector (a : Point) (i : Fin (5+2)) : R :=
  Fin.addCases (motive:=fun _=>R) (fun _ : Fin 5=>0) (oppositeCoeff a.x a.y) i

theorem normal_point_fixed_tail (a : Point) : normalPoint (fixedTailVector a)=a := by
  cases a
  change Point.mk
    (Fin.addCases (motive:=fun _=>R) (fun _ : Fin 5=>0) (oppositeCoeff _ _) (Fin.natAdd 5 (0:Fin 2)))
    (Fin.addCases (motive:=fun _=>R) (fun _ : Fin 5=>0) (oppositeCoeff _ _) (Fin.natAdd 5 (1:Fin 2)))=_
  rw [Fin.addCases_right,Fin.addCases_right]
  rfl

theorem normal_point_head_recovers (x : Fin (5+2)→R)
    (h : ∀ j : Fin 5,x (Fin.castAdd 2 j)=0) :
    x=fixedTailVector (normalPoint x) := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa [fixedTailVector] using h j
  · unfold fixedTailVector
    rw [Fin.addCases_right]
    have E : j=0 ∨ j=1 := by omega
    rcases E with E|E <;> subst j <;> rfl

theorem fixed_tail_dot (a b : Point) : dot (fixedTailVector a) (fixedTailVector b)=score a b := by
  rw [normal_point_score (fun i=>by simp [fixedTailVector]),normal_point_fixed_tail,normal_point_fixed_tail]

theorem normal_rotate_canonical_limits (V : Nat→Fin 5→Fin (5+2)→R)
    (h : ∀ t,TrivialKernel (normalHead (V t)))
    (ha : ∀ i j,RealConverges (fun t=>V t i j) (basisVec (Fin.castAdd 2 i) j))
    (a : Point) :
    (∀ j,RealConverges (fun t=>normalRotateE (normalGraphX (V t) (h t)) (normalGraphY (V t) (h t))
      a.x a.y j) (fixedTailVector a j)) ∧
    (∀ j,RealConverges (fun t=>normalRotateF (normalGraphX (V t) (h t)) (normalGraphY (V t) (h t))
      a.x a.y j) (fixedTailVector ⟨-a.y,a.x⟩ j)) := by
  let x := fixedTailVector ⟨1,0⟩
  let y := fixedTailVector ⟨0,1⟩
  have hx : (fun j : Fin (5+2)=>Fin.addCases (motive:=fun _=>R)
      (fun _ : Fin 5=>0) (basisVec (0:Fin 2)) j)=x := by
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [x,fixedTailVector]
    · unfold x fixedTailVector
      rw [Fin.addCases_right,Fin.addCases_right]
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i <;> simp [basisVec,oppositeCoeff] <;> rfl
  have hy : (fun j : Fin (5+2)=>Fin.addCases (motive:=fun _=>R)
      (fun _ : Fin 5=>0) (basisVec (1:Fin 2)) j)=y := by
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [y,fixedTailVector]
    · unfold y fixedTailVector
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
  have ex : dot x x=1 := by dsimp [x]; rw [fixed_tail_dot];unfold score;grind
  have ey : dot y y=1 := by dsimp [y]; rw [fixed_tail_dot];unfold score;grind
  have tail (b : Point) (i : Fin 2) : fixedTailVector b (Fin.natAdd 5 i)=oppositeCoeff b.x b.y i := by
    unfold fixedTailVector
    rw [Fin.addCases_right]
  have M p q (j : Fin (5+2)) : vectorMix x y p q j=fixedTailVector ⟨p,q⟩ j := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [x,y,vectorMix,fixedTailVector,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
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
