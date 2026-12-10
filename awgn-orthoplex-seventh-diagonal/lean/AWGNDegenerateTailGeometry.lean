import AWGNDegenerateRatioBounds
import AWGNDegenerateThreeEnergy
import AWGNFourRaySignedOrientation
import AWGNFourRayCrossClassification

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open PlanarAux (Point score perp OppositePlanarRays)

theorem perp_opp_angles (a b f : Point) (h : OppositePlanarRays a b)
    (h₀ : perp a f≠0) :
    let s := orientationSign (perp a f)
    0<s*perp a f ∧ s*perp b f<0 := by
  intro s
  have H : 0<s*perp a f := orientation_sign_positive _ h₀
  obtain ⟨p,q,hp,hq,hx,hy⟩ := h
  have E : p*(s*perp a f)+q*(s*perp b f)=0 := by
    have L := congrArg (fun x : R=>s*x*f.y) hx
    have M := congrArg (fun x : R=>s*x*f.x) hy
    unfold perp
    grind
  have P := AwgnFieldToolkit.mul_pos hp H
  refine ⟨H,?_⟩
  by_cases F : s*perp b f<0
  · exact F
  · have J := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hq) (show 0≤s*perp b f by grind)
    grind

theorem score_finite_pair_nonnegative_of_common_polar
    (a b r s : Point) (ha : 0<score a a) (hb : 0<score b b)
    (ar : score a r=0) (as' : score a s=0) (ab : score a b=0)
    (br : score b r≤0) (bs : score b s≤0) : 0≤score r s := by
  have A := PlanarAux.orthogonal_planar_pair_collinear a b r ha ab ar
  have B := PlanarAux.orthogonal_planar_pair_collinear a b s ha ab as'
  have E := PlanarAux.perpendicular_identity b r s
  rw [A,B] at E
  have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -score b r by grind) (show 0≤ -score b s by grind)
  by_cases K : 0≤score r s
  · exact K
  · have G := AwgnFieldToolkit.mul_pos hb (show 0< -score r s by grind)
    grind

theorem tail_point_perp_weights {m n : Nat} (X : Fin n→Fin (m+2)→R)
    (α : Fin n→R) (F : Point) (s : R) :
    s*perp (tailPoint (coordinates X α)) F =
       finSum (fun i=>α i*(s*perp (tailPoint (X i)) F)) := by
  let u := fun i=>α i*(tailPoint (X i)).x
  let v := fun i=>α i*(tailPoint (X i)).y
  change s*(finSum u*F.y-finSum v*F.x)=_
  have E : (fun i=>α i*(s*perp (tailPoint (X i)) F))=
    (fun i=> (s*F.y)*u i-(s*F.x)*v i) := by
    funext i
    dsimp [u,v,perp]
    grind
  rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_scale]
  grind

theorem normal_line_of_zero_tail_perp {m : Nat} (V : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead V)) (X Y : Fin (m+2)→R)
    (hx : ∀ j,dot (V j) X=0) (hy : ∀ j,dot (V j) Y=0)
    (nz : ∃ i : Fin 2,normalTail Y i≠0)
    (hp : perp (tailPoint X) (tailPoint Y)=0) :
    ∃ r:R,∀ j,X j=r*Y j := by
  have fin (r : R) (he : ∀ j,normalTail X j=r*normalTail Y j) : ∀ j,X j=r*Y j := by
    have H : X=(fun j=>r*Y j) := normal_graph_same_tail V h X _ hx
      (fun i=>by rw [dot_scale_right_real,hy];grind) (funext he)
    exact fun j=>congrFun H j
  obtain ⟨i,hi⟩ := nz
  have E : i=0 ∨ i=1 := by omega
  rcases E with E|E <;> subst i
  · let r := normalTail X 0/normalTail Y 0
    have J : r*normalTail Y 0=normalTail X 0 := AwgnFieldToolkit.div_mul_cancel hi
    refine ⟨r,fin r (fun k=>?_ )⟩
    have K : k=0 ∨ k=1 := by omega
    rcases K with K|K <;> subst k
    · exact J.symm
    · change normalTail X 0*normalTail Y 1-normalTail X 1*normalTail Y 0=0 at hp
      have H : (normalTail X 1-r*normalTail Y 1)*normalTail Y 0=0 := by grind
      grind
  · let r := normalTail X 1/normalTail Y 1
    have J : r*normalTail Y 1=normalTail X 1 := AwgnFieldToolkit.div_mul_cancel hi
    refine ⟨r,fin r (fun k=>?_ )⟩
    have K : k=0 ∨ k=1 := by omega
    rcases K with K|K <;> subst k
    · change normalTail X 0*normalTail Y 1-normalTail X 1*normalTail Y 0=0 at hp
      have H : (normalTail X 0-r*normalTail Y 0)*normalTail Y 1=0 := by grind
      grind
    · exact J.symm

def threeClippedWeights (α : Fin 2→R) (θ γ : R) (i : Fin 3) : R :=
  Fin.addCases (motive:=fun _=>R) (fun i=>θ*α i) (fun _ : Fin 1=>γ) i

theorem three_clipped_weights_mass (α : Fin 2→R) (θ γ : R)
    (hα : ∀ i,0≤α i) (hθ : 0≤θ) (hγ : 0≤γ)
    (ma : finSum α=1) (mm : θ+γ=1) :
    (∀ i,0≤threeClippedWeights α θ γ i) ∧ finSum (threeClippedWeights α θ γ)=1 := by
  refine ⟨fun i=>?_,?_⟩
  · refine Fin.addCases (motive:=fun i=>0≤threeClippedWeights α θ γ i) (fun j : Fin 2=>?_) (fun _ : Fin 1=>?_) i
    · simpa only [threeClippedWeights,Fin.addCases_left] using AwgnFieldToolkit.mul_nonneg hθ (hα j)
    · simpa only [threeClippedWeights,Fin.addCases_right] using hγ
  · unfold threeClippedWeights
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
    simp only [Fin.addCases_left,Fin.addCases_right]
    rw [AwgnFieldProjection.finSum_scale,ma,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    grind

theorem three_clipped_weights_coordinates {d : Nat} (X : Fin 5→Fin d→R)
    (α : Fin 2→R) (θ γ : R) :
    coordinates (fun i=>X (spanThreeIndex i)) (threeClippedWeights α θ γ)=
      vectorMix (coordinates (fun i=>X (degenerateFirst i)) α) (X degenerateThird) θ γ := by
  funext j
  unfold coordinates threeClippedWeights vectorMix
  rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
  simp only [Fin.addCases_left,Fin.addCases_right]
  have A (i : Fin 2) : spanThreeIndex (Fin.castAdd 1 i)=degenerateFirst i := by
    apply Fin.ext;rfl
  have B (i : Fin 1) : spanThreeIndex (Fin.natAdd 2 i)=degenerateThird := by
    have H : i=0 := by omega
    subst i
    decide
  rw [AwgnFieldProjection.finSum_succ (n:=0),AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  simp only [A,B]
  rw [←AwgnFieldProjection.finSum_scale]
  congr
  funext i
  grind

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
