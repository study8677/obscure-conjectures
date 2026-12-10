import AWGNMultistageRegularFrameScores
import AWGNEighthPairSingletonOwnerMaps

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 2600000 in
theorem multistage_regular_virtual_coefficients_from_physical_frame {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (Ssrc : Fin a→CentroidBlock m)
    (sg : ∀ i,good (Ssrc i)) (dist : ∀ i j,i≠j→Ssrc i≠Ssrc j)
    (Cbound : R) (C0b : 0≤Cbound)
    (covers : ∀ t i,(∀ j,o i≠Ssrc j)→centroidRawProfile (Z t (o i))≤Cbound)
    (s : Nat→R) (K H Q C G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (u η θ : Nat→Fin a→R) (L : Nat→R)
    (sp : ∀ t,0<s t) (Lp : ∀ t,0<L t) (sL : RealConverges s 0)
    (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i) (hp : ∀ t i,0≤η t i) (le : ∀ t i,η t i≤θ t i)
    (tDef : ∀ t i,θ t i=u t i/L t) :
    let X := fun t i=>Z t (Ssrc i)
    let N := fun t i=>centroidRawProfile (X t i)
    let hW := frame.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (X t) (η t)
    let owner := fun i=>virtualOwnerTag Ssrc (o i)
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j)))) →
    (∀ i,RealConverges (fun t=>s t*s t*s t*N t i/θ t i) 0) →
    (∀ i,RealConverges (fun t=>s t*N t i*θ t i) 0) →
    ∃ J : Nat,∃ eps : Nat→R,(∀ t,0≤eps t) ∧ RealConverges eps 0 ∧
      ∀ t i,realAbs (projectionCoefficients (W (t+J)) (hW (t+J)) (U (t+J)) i)≤
        eps t*mixedOwnerRadius owner s θ (t+J) i := by
  intro X N hW U owner pack freer weighted
  obtain ⟨shr,s0,H0,Q0,C0,G0,og,hi,_,ow,eq,coarse,xc,sm,sharp,xy,cap⟩ := frame
  have yes i j (H : owner i=some j) : o i=Ssrc j := virtual_owner_some_label Ssrc (o i) j H
  have no i (H : owner i=none) j : o i≠Ssrc j := virtual_owner_none_outside Ssrc (o i) H j
  let Nw := fun t r=>centroidRawProfile (Z t (o r))
  have nws t r j (I : owner r=some j) : Nw t r=N t j := by
    dsimp [Nw,N,X]
    rw [yes r j I]
  have nwf t r (I : owner r=none) : Nw t r≤Cbound := covers t r (no r I)
  have E := multistage_regular_physical_entry_limits W X owner s u θ N Nw L H Q G C Cbound K H0 Q0 G0 C0
    C0b sp Lp up tp tDef (fun t j=>centroid_raw_profile_nonneg _) (fun t j=>centroid_raw_profile_nonneg _)
    nws nwf coarse ?_ ?_ ?_ sL (fun j=>shr _ (sg j)) weighted pack freer
  · exact masked_owner_coefficients_from_virtual_entries W hW X owner s θ η sp tp hp le E.1 E.2
  · intro t a b
    rw [dot_comm]
    have E:=xc t (Ssrc a) (sg a) b
    dsimp [X,N,Nw]
    grind only
  · intro t r q u v Ir Iq ne
    have neq : o r≠o q := by rw [yes r u Ir,yes q v Iq];exact dist u v ne
    have h := sharp t r q neq
    rwa [yes r u Ir,yes q v Iq] at h
  · intro t j r u Ir ne
    have neq : o r≠Ssrc j := by rw [yes r u Ir];exact dist u j ne
    have e := xy t r (Ssrc j) (sg j) neq
    rwa [yes r u Ir] at e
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
