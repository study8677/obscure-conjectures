import AWGNEighthThreeCompactRays
import AWGNNonacuteZeroDeterminant
import AWGNEighthCoupledPhysicalLineFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel mul_pos)

def OpposedNormalRays {d : Nat} (p q : Fin d→R) : Prop :=
  ∃ r : R,0<r ∧ ∀ j,q j= -(r*p j)

theorem opposed_normal_from_two_positive_coefficients {d : Nat} (p q : Fin d→R)
    (H : ∃ a b : R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) : OpposedNormalRays p q := by
  obtain ⟨a,b,ap,bp,E⟩ := H
  have p0 := (dual_positive_quantities_nonzero _ _ ap bp).2.2.2
  have A := div_mul_cancel (a:=a) (show b≠0 by grind only)
  have B := div_mul_cancel (a:=(1:R)) (show b≠0 by grind only)
  refine ⟨a/b,p0,fun j=>?_⟩
  have J := congrArg (fun z:R=>z*(1/b)) (E j)
  grind only

theorem opposed_normal_rays_swap {d : Nat} (p q : Fin d→R) (H : OpposedNormalRays p q) :
    OpposedNormalRays q p := by
  obtain ⟨r,rp,h⟩ := H
  have I := div_mul_cancel (a:=(1:R)) (show r≠0 by grind only)
  exact ⟨1/r,inverse_positive_of_positive _ rp,fun j=>by rw [h];grind only⟩

set_option maxHeartbeats 6000000 in
theorem two_remaining_rays_in_opposed_normal_plane {n : Nat}
    (W : Fin n→Fin (n+2)→R) (Wi : CoordinateIndependent W)
    (p q e f : Fin (n+2)→R)
    (pn : ∀ i,dot (W i) p=0) (en : ∀ i,dot (W i) e=0) (fn : ∀ i,dot (W i) f=0)
    (pp : 0<dot p p) (ee : 0<dot e e) (ff : 0<dot f f)
    (op : OpposedNormalRays p q) (ep : dot e p≤0) (eq : dot e q≤0)
    (fp : dot f p≤0) (fq : dot f q≤0) (ef : dot e f≤0) :
    dot p e=0 ∧ dot p f=0 ∧ OpposedNormalRays e f := by
  obtain ⟨r,rp,op⟩ := op
  have e0 := pair_opposite_polar_zero e p q r rp op ep eq
  have f0 := pair_opposite_polar_zero f p q r rp op fp fq
  refine ⟨e0,f0,?_⟩
  obtain ⟨Bi,N⟩ := one_extra_reference_for_normal_compression (d:=1) W p Wi pp pn
  let B := AwgnFieldProjection.joinVectors W (fun _ : Fin 1=>p)
  obtain ⟨Q,D,_⟩ := fixed_normal_subspace_dot_compression (d:=1) B Bi
  have En := N e en e0
  have Fn := N f fn f0
  have er : dot e e=Q e 0*Q e 0 := by
    rw [←D e e En]
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have fr : dot f f=Q f 0*Q f 0 := by
    rw [←D f f Fn]
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have erfr : dot e f=Q e 0*Q f 0 := by
    rw [←D e f En]
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have fd : ∃ j,f j≠0 := by
    classical
    by_cases z : ∃ j,f j≠0
    · exact z
    · have h : f=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun n=>z ⟨j,n⟩))
      have t := ff
      rw [h,AwgnFieldProjection.dot_zero_right] at t
      grind only
  exact normal_nonacute_nonzero_det_nonpositive_opposed e f ee fd ef (by rw [er,fr,erfr];grind only)

set_option maxHeartbeats 6500000 in
theorem four_nonacute_normal_rays_split_oppositely {n : Nat}
    (W : Fin n→Fin (n+2)→R) (Wi : CoordinateIndependent W)
    (a b c d : Fin (n+2)→R)
    (an : ∀ i,dot (W i) a=0) (bn : ∀ i,dot (W i) b=0)
    (cn : ∀ i,dot (W i) c=0) (dn : ∀ i,dot (W i) d=0)
    (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c) (dp : 0<dot d d)
    (ab : dot a b≤0) (ac : dot a c≤0) (bc : dot b c≤0)
    (ad : dot a d≤0) (bd : dot b d≤0) (cd : dot c d≤0) :
    (OpposedNormalRays a b ∧ OpposedNormalRays c d ∧ dot a c=0) ∨
    (OpposedNormalRays a c ∧ OpposedNormalRays b d ∧ dot a b=0) ∨
    (OpposedNormalRays b c ∧ OpposedNormalRays a d ∧ dot b a=0) := by
  have rev (x y : Fin (n+2)→R) (h : dot x y≤0) : dot y x≤0 := by rwa [dot_comm]
  rcases three_nonacute_compact_rays_in_normal_plane W Wi a b c an bn cn ap bp cp ab ac bc with ab'|ac'|bc'|⟨_,_,_,_,_,_,zero⟩
  · have op := opposed_normal_from_two_positive_coefficients a b ab'
    obtain ⟨e0,_,opCD⟩ := two_remaining_rays_in_opposed_normal_plane W Wi a b c d an cn dn ap cp dp op
      (rev _ _ ac) (rev _ _ bc) (rev _ _ ad) (rev _ _ bd) cd
    exact Or.inl ⟨op,opCD,e0⟩
  · have op := opposed_normal_from_two_positive_coefficients a c ac'
    obtain ⟨e0,_,opBD⟩ := two_remaining_rays_in_opposed_normal_plane W Wi a c b d an bn dn ap bp dp op
      (rev _ _ ab) bc (rev _ _ ad) (rev _ _ cd) bd
    exact Or.inr (Or.inl ⟨op,opBD,e0⟩)
  · have op := opposed_normal_from_two_positive_coefficients b c bc'
    obtain ⟨e0,_,opAD⟩ := two_remaining_rays_in_opposed_normal_plane W Wi b c a d bn an dn bp ap dp op
      ab ac (rev _ _ bd) (rev _ _ cd) ad
    exact Or.inr (Or.inr ⟨op,opAD,e0⟩)
  · have Z := zero d dn ad bd cd
    rw [Z,AwgnFieldProjection.dot_zero_right] at dp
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
