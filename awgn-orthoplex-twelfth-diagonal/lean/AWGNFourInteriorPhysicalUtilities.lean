import AWGNPhysicalFourInteriorResult

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnBisection (StrictSteps)

theorem physical_mixed_frame_along_strict_steps {m n d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (W : Nat→Fin n→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (f : Nat→Nat) (hf : StrictSteps f)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G) :
    PhysicalMixedFrameTail (fun t=>Z (f t)) (fun t=>W (f t)) o good (fun t=>s (f t)) K H Q S G := by
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,wi,⟨W0,WL⟩,own,same,gc,xc,sm,gs,xs,cap⟩ := frame
  exact ⟨fun D dg=>limit_along_strict_steps _ _ (shr D dg) f hf,fun t=>s0 _,H0,Q0,S0,G0,og,fun t=>wi _,
    ⟨W0,fun i j=>limit_along_strict_steps _ _ (WL i j) f hf⟩,
    fun t=>own _,fun t=>same _,fun t=>gc _,fun t=>xc _,fun t=>sm _,fun t=>gs _,fun t=>xs _,fun t=>cap _⟩

theorem strict_interior_polar_original_receiver_zero {n : Nat}
    (Rot : FixedOrthogonalMap (n+3)) (e p q u f : Fin (n+3)→R)
    (eh : ∀ i : Fin n,Rot.run e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane (Rot.run e) (Rot.run p))
    (qh : InCommonNormalPlane (Rot.run e) (Rot.run q))
    (fh : InCommonNormalPlane (Rot.run e) (Rot.run f))
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (a b : R) (ap : 0<a) (bp : 0<b) (E : ∀ j,u j= -(a*p j+b*q j))
    (pz : dot p f≤0) (qz : dot q f≤0) (uz : dot u f≤0) :
    f=(fun _=>0) := by
  let X : Fin 2→Fin (n+3)→R := Fin.cases p (fun _=>q)
  let w : Fin 2→R := Fin.cases (-a) (fun _=>-b)
  have Eq : u=AwgnFieldProjection.coordinates X w := by
    funext j
    unfold AwgnFieldProjection.coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have Z := E j
    change u j=(-a)*p j+(-b)*q j
    grind only
  have er : ∀ j,Rot.run u j= -(a*Rot.run p j+b*Rot.run q j) := by
    intro j
    rw [Eq,fixed_orthogonal_map_coordinates]
    unfold AwgnFieldProjection.coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (-a)*Rot.run p j+(-b)*Rot.run q j=_
    grind only
  have H := common_plane_interior_polar_receiver_zero (Rot.run e) (Rot.run p) (Rot.run q) (Rot.run u)
    (Rot.run f) eh (by rwa [Rot.dot_preserve]) ph qh fh
    (by simpa only [Rot.dot_preserve] using det) a b ap bp er
    (by rwa [Rot.dot_preserve]) (by rwa [Rot.dot_preserve]) (by rwa [Rot.dot_preserve])
  apply orthogonal_map_injective Rot
  rwa [fixed_orthogonal_map_zero]
  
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
