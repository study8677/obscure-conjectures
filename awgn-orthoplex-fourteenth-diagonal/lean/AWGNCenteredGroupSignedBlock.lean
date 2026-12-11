import AWGNManyAtomPartialPhysicalCancel
import AWGNMovingIndependentProbeCancel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

theorem centered_group_linear_calibration_add {a h d : Nat} (A : Fin a→Fin d→R) (α : Fin a→R)
    (D : Fin h→Fin a→R) (c : Fin h→R) (k : R) (kp : 0<k) (j : Fin d) :
    k*coordinates A (fun i=>α i+finSum (fun u=>c u*D u i)/k) j=
      k*coordinates A α j+coordinates (fun u=>coordinates A (D u)) c j := by
  have nz : k≠0 := by grind only
  have F i : k*(α i+finSum (fun u=>c u*D u i)/k)*A i j=
      (k*α i)*A i j+finSum (fun u=>c u*(D u i*A i j)) := by
    have Z := div_mul_cancel (a:=finSum (fun u=>c u*D u i)) nz
    rw [show (fun u=>c u*(D u i*A i j))=(fun u=>A i j*(c u*D u i)) by funext u;grind only,
      AwgnFieldProjection.finSum_scale]
    grind only
  unfold coordinates
  rw [←AwgnFieldProjection.finSum_scale,←AwgnFieldProjection.finSum_scale]
  have H : (fun i=>k*((α i+finSum (fun u=>c u*D u i)/k)*A i j))=
      (fun i=>(k*α i)*A i j+finSum (fun u=>c u*(D u i*A i j))) := by
    funext i
    have G := F i
    grind only
  rw [H,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_swap]
  congr 1
  · exact congrArg finSum (funext (fun i=>by grind only))
  · exact congrArg finSum (funext (fun i=>by rw [AwgnFieldProjection.finSum_scale]))

set_option maxHeartbeats 7000000 in
theorem centered_group_corrected_mass_block {a h d : Nat}
    (A : Nat→Fin a→Fin d→R) (β : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R)
    (w u g p : Nat→R) (c : Nat→Fin h→R)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (gp : ∀ t,0<g t)
    (bp : ∀ t i,0<β t i) (p₀ : R) (p₀p : 0<p₀) (pL : RealConverges p p₀) (cL : ∀ i,RealConverges (fun t=>c t i) 0)
    (gap : RealConverges (fun t=>g t/u t) 0)
    (room : ∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t i j/(g t*β t j))≤M) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,
      (∀ t i,0<θ t i ∧ (p (t+J)*u (t+J)/w (t+J))*β (t+J) i≤2*θ t i ∧
        θ t i≤2*((p (t+J)*u (t+J)/w (t+J))*β (t+J) i)) ∧
      ∀ t j,w (t+J)*coordinates (A (t+J)) (θ t) j=
        p (t+J)*u (t+J)*coordinates (A (t+J)) (β (t+J)) j+
        coordinates (fun i=>coordinates (A (t+J)) (D (t+J) i)) (c (t+J)) j := by
  let δ := fun t i=>c t i/p t
  have dl i : RealConverges (fun t=>δ t i) 0 := by
    have h := limit_mul _ _ _ _ (cL i) (convergent_inverse_of_positive_limit _ _ p₀p pL)
    have e t : δ t i=c t i*(1/p t) := by dsimp [δ];grind only
    simpa only [e,AwgnFieldToolkit.zero_mul] using h
  have AB := many_atom_signed_room_refine D g u β gp up bp gap room
  obtain ⟨p',J₁,hp⟩ := many_atom_correction_positive u β D δ up bp dl (fun i j=>by
    obtain ⟨N,H⟩ := (AB i j).2
    exact ⟨2,by grind only,N,H⟩)
  obtain ⟨J₂,h₂⟩ := limit_strict_positive_eventually pL p₀p
  let J := J₁+J₂
  let T := fun t=>t+J
  let base := fun t i=>β (T t) i+finSum (fun j=>δ (T t) j*D (T t) j i)/u (T t)
  let μ := fun t=>p (T t)*u (T t)/w (T t)
  have pp t : 0<p (T t) := h₂ _ (by dsimp [T,J];omega)
  have mp t : 0<μ t := (dual_positive_quantities_nonzero _ _ (mul_pos (pp t) (up _)) (wp _)).2.2.2
  have bb t i : 0<base t i ∧ β (T t) i≤2*base t i ∧ base t i≤2*β (T t) i := by
    have eq : t+J₂+J₁=T t := by dsimp [T,J];omega
    simpa only [base,eq] using hp (t+J₂) i
  refine ⟨J,(fun t i=>μ t*base t i),?_,?_⟩
  · intro t i
    have hh := bb t i
    have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hh.2.1 (le_of_lt (mp t))
    have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hh.2.2 (le_of_lt (mp t))
    exact ⟨mul_pos (mp t) hh.1,by grind only,by grind only⟩
  · intro t j
    change w (T t)*coordinates (A (T t)) (fun i=>μ t*base t i) j=_
    rw [AwgnFieldProjection.coordinates_scale]
    have H := centered_group_linear_calibration_add (A (T t)) (β (T t)) (D (T t)) (δ (T t)) (u (T t)) (up _) j
    change u (T t)*coordinates (A (T t)) (base t) j=_ at H
    have z : c (T t)=(fun i=>p (T t)*δ (T t) i) := funext (fun i=>by
      have d := div_mul_cancel (a:=c (T t) i) (show p (T t)≠0 from by have e:=pp t;grind only)
      dsimp [δ]
      grind only)
    have eql : w (T t)*μ t=p (T t)*u (T t) := by
      have d := div_mul_cancel (a:=p (T t)*u (T t)) (show w (T t)≠0 from by have e:=wp (T t);grind only)
      dsimp [μ]
      grind only
    change w (T t)*(μ t*coordinates (A (T t)) (base t) j)=
      p (T t)*u (T t)*coordinates (A (T t)) (β (T t)) j+
        coordinates (fun i=>coordinates (A (T t)) (D (T t) i)) (c (T t)) j
    rw [z,AwgnFieldProjection.coordinates_scale]
    grind only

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
