import AWGNEighthPhysicalTwoPairsExteriorCovering

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

theorem covering_relative_score_tail_shift (U V : Nat→R) (K : R) (J : Nat)
    (E : RelativeScoreTail U V K) :
    RelativeScoreTail (fun t=>U (t+J)) (fun t=>V (t+J)) K := by
  obtain ⟨cap,a,b,ap,bp,aL,bL,err⟩ := E
  exact ⟨fun t=>cap _,fun t=>a (t+J),fun t=>b (t+J),fun t=>ap _,fun t=>bp _,
    convergence_after_common_tail _ _ aL J,convergence_after_common_tail _ _ bL J,fun t=>err _⟩

theorem exterior_covering_pair_packet_shift {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (α : Nat→Fin 2→R) (s w : Nat→R) (K L : R)
    (p : Fin d→R) (P : Nat→Fin d→R) (J : Nat)
    (E : ExteriorPairCoveringProjectedPacket W Z o good A α s w K L p P) :
    ExteriorPairCoveringProjectedPacket (fun t=>W (t+J)) (fun t=>Z (t+J)) o good A
      (fun t=>α (t+J)) (fun t=>s (t+J)) (fun t=>w (t+J)) K L p (fun t=>P (t+J)) := by
  obtain ⟨pL,pM,rx,⟨e,e0,⟨c,eL⟩,ax⟩,⟨r,idx,ro,hi,ow,cov,rep⟩⟩ := E
  exact ⟨fun j=>convergence_after_common_tail _ _ (pL j) J,pM,
    fun D dg ne=>covering_relative_score_tail_shift _ _ _ J (rx D dg ne),
    ⟨fun t=>e (t+J),fun t=>e0 _,⟨c,convergence_after_common_tail _ _ eL J⟩,fun t=>ax _⟩,
    ⟨r,idx,ro,fun t=>hi (t+J),ow,cov,fun t=>rep _⟩⟩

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
