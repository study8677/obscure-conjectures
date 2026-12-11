import AWGNEighthExteriorVirtualOwnerFamily
import AWGNMaskedVirtualOwnerReceiver
import AWGNDualFiniteReceiverBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 2600000 in
theorem eighth_exterior_dual_singleton_raw_relative_from_family {m n d k b : Nat}
    (W : Nat→Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (Ssrc : Fin 5→CentroidBlock m) (g : Fin 5→Fin b)
    (sg : ∀ i,good (Ssrc i)) (Dsep : ∀ i,i≠exteriorSiteD→Ssrc i≠Ssrc exteriorSiteD) (dist : ∀ i j,g i≠g j→Ssrc i≠Ssrc j)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R)
    (coverage : ∀ i,(∀ j,o i≠Ssrc j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s : Nat→R) (K H Q C G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (K0 : 0≤K)
    (live : Fin 5→Bool) (active : ∀ i,live i=false↔i=exteriorSiteD)
    (α θ : Nat→Fin 5→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R) :
    let X := fun t i=>Z t (Ssrc i)
    let N := fun t i=>centroidRawProfile (X t i)
    let hW := frame.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (maskOwnerSource live (X t)) (θ t)
    VirtualOwnerScaleFamily g s α θ N w lam L P D →
    (∀ t i j,g i≠g j→(α t i*α t j)*(K-dot (X t i) (X t j))≤D t (g i) (g j)) →
    (∀ t,finSum (fun i=>if live i then θ t i else 0)=1) →
    ∃ J : Nat, RelativeScoreTail (fun t=>dot (U (t+J)) (X (t+J) exteriorSiteD))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hW (t+J)) (U (t+J)))
        (orthogonalResidual (W (t+J)) (hW (t+J)) (X (t+J) exteriorSiteD))) K := by
  classical
  intro X N hW U rates gap mass
  obtain ⟨shr,s0,H0,Q0,C0,G0,og,hi,_,ow,eq,coarse,xc,sm,sharp,xy,cap⟩ := frame
  let owner : Fin n→Option (Fin 5) := fun i=>
    if h : ∃ j,o i=Ssrc j then some (Classical.choose h) else none
  have yes i j (H : owner i=some j) : o i=Ssrc j := by
    by_cases E : ∃ j,o i=Ssrc j
    · have I := Classical.choose_spec E
      unfold owner at H
      simp only [dite_eq_left E,Option.some.injEq] at H
      rwa [H] at I
    · unfold owner at H
      simp only [dite_eq_right E,reduceCtorEq] at H
  have no i (H : owner i=none) j : o i≠Ssrc j := by
    intro E
    have I : ∃ j,o i=Ssrc j := ⟨j,E⟩
    unfold owner at H
    simp only [dite_eq_left I,reduceCtorEq] at H
  obtain ⟨M,Mp,Mb⟩ := finite_receiver_profiles_have_uniform_bound Z F f fl
  obtain ⟨B,Bp,bb⟩ := dual_global_positive_bound_of_convergence
    (fun t=>s t*centroidRawProfile (X t exteriorSiteD)) 0 (shr _ (sg exteriorSiteD))
  have Bb t : s t*centroidRawProfile (X t exteriorSiteD)≤B :=
    le_trans (realAbs_bounds _).2.2 (bb t)
  let Nw := fun t r=>centroidRawProfile (Z t (o r))
  have nws t r j (I : owner r=some j) : Nw t r=N t j := by
    dsimp [Nw,N,X]
    rw [yes r j I]
  have nwf t r (I : owner r=none) : Nw t r≤M := by
    obtain ⟨j,E⟩ := coverage r (no r I)
    dsimp [Nw]
    rw [E]
    exact Mb t j
  have mulbound t u v (ne : g u≠g v) (A G : R) (G0 : 0≤G)
      (B : A≤G*(K-dot (X t u) (X t v))) : A*(α t u*α t v)≤G*D t (g u) (g v) := by
    have e := mul_nonneg (le_of_lt (rates.ap t u)) (le_of_lt (rates.ap t v))
    have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_right B e
    have j := mul_le_mul_of_nonneg_left (gap t u v ne) G0
    grind only
  have sGram t r q u v (Ir : owner r=some u) (Iq : owner q=some v) (ne : g u≠g v) :
      realAbs (axisDefect (W t) r q)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v) := by
    have neq : o r≠o q := by rw [yes r u Ir,yes q v Iq];exact dist u v ne
    have h := sharp t r q neq
    rw [yes r u Ir,yes q v Iq] at h
    exact mulbound t u v ne _ _ (mul_nonneg G0 (mul_nonneg (s0 t) (s0 t))) h
  have sForce t j r u (Ir : owner r=some u) (ne : g u≠g j) :
      realAbs (dot (W t r) (X t j))*(α t u*α t j)≤C*s t*D t (g u) (g j) := by
    have neq : o r≠Ssrc j := by rw [yes r u Ir];exact dist u j ne
    have e := xy t r (Ssrc j) (sg j) neq
    rw [yes r u Ir] at e
    exact mulbound t u j ne _ _ (mul_nonneg C0 (s0 t)) e
  have not_live_of_label_eq l (E : Ssrc l=Ssrc exteriorSiteD) : live l=false := by
    apply (active l).mpr
    by_cases ne : l=exteriorSiteD
    · exact ne
    · exact False.elim (Dsep l ne E)
  exact physical_masked_virtual_owner_receiver W hW X (fun t=>X t exteriorSiteD) owner g live s
    α θ N w lam L P D rates Nw H Q G M K C (Q*M*B) H0 Q0 G0 (le_of_lt Mp) K0 C0
    (mul_nonneg (mul_nonneg Q0 (le_of_lt Mp)) (le_of_lt Bp))
    (fun _ _=>centroid_raw_profile_nonneg _) nws nwf coarse sGram
    (fun t a b=>by rw [dot_comm];have E:=xc t (Ssrc a) (sg a) b;dsimp [X,N,Nw];grind only) sForce mass
    (fun t j h=>cap t _ _ (sg j) (sg exteriorSiteD) (by
      intro E
      by_cases ne : j=exteriorSiteD
      · have F := (active j).mpr ne
        rw [h] at F
        contradiction
      · exact Dsep j ne E))
    (fun t j l H alive=>by
      have hn : o j≠Ssrc exteriorSiteD := by
        rw [yes j l H]
        intro E
        have eq := not_live_of_label_eq l E
        rw [alive] at eq
        contradiction
      have P := xy t j _ (sg exteriorSiteD) hn
      rwa [yes j l H] at P)
    (fun t j l H dead=>by
      have E := (active l).mp dead
      exact ow t j _ (sg exteriorSiteD) ((yes j l H).trans (congrArg Ssrc E)))
    (fun t j freeJ=>by
      rw [dot_comm]
      have P := xc t _ (sg exteriorSiteD) j
      have e := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (nwf t j freeJ)
        (mul_nonneg Q0 (mul_nonneg (s0 t) (centroid_raw_profile_nonneg (X t exteriorSiteD))))
      have f := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (Bb t) (mul_nonneg Q0 (le_of_lt Mp))
      dsimp only [Nw,X] at *
      grind only)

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
