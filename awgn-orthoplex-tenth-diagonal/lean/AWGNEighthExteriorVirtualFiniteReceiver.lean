import AWGNEighthExteriorVirtualOwnerFamily
import AWGNPhysicalMaskedFiniteRelative
import AWGNDualFiniteReceiverBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 2600000 in
theorem eighth_exterior_dual_finite_raw_relative_from_family {m n d k b : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (Ssrc : Fin 5→CentroidBlock m) (g : Fin 5→Fin b)
    (sg : ∀ i,good (Ssrc i)) (Dsep : ∀ i,i≠exteriorSiteD→Ssrc i≠Ssrc exteriorSiteD) (dist : ∀ i j,g i≠g j→Ssrc i≠Ssrc j)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠Ssrc j)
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
    (∀ t,1≤θ t exteriorSiteD/s t) →
    RealConverges (fun t=>s t*(K-dot (U t) (X t exteriorSiteD))) 0 →
    ∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (F i)))
      (fun t=>dot (orthogonalResidual (W t) (hW t) (U t))
        (orthogonalResidual (W t) (hW t) (Z t (F i)))) K := by
  classical
  intro X N hW U rates gap mass large gapSmall i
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
  obtain ⟨B,Bp,Bb⟩ := moving_owner_finite_receiver_uniform_dot W W0
    (fun t=>Z t (F i)) (f i) WL (fl i)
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
  exact physical_masked_virtual_owner_finite_relative W hW X (fun t=>Z t (F i))
    (fun t=>X t exteriorSiteD) owner g live s
    α θ N w lam L P D rates Nw H Q G M K C B H0 Q0 G0 (le_of_lt Mp) K0 C0 (le_of_lt Bp)
    (fun _ _=>centroid_raw_profile_nonneg _) nws nwf coarse sGram
    (fun t a b=>by rw [dot_comm];have E:=xc t (Ssrc a) (sg a) b;dsimp [X,N,Nw];grind only) sForce mass
    (fun t j _=>cap t _ _ (sg j) (fg i) (Ne.symm (fd i j)))
    (fun t j l H _=>by
      have hn : o j≠F i := by rw [yes j l H];exact Ne.symm (fd i l)
      have P := xy t j _ (fg i) hn
      rwa [yes j l H] at P)
    (fun t j=>by rw [dot_comm];exact Bb t j)
    (fun t j d=>by rw [(active j).mp d];exact large t)
    (fun t j alive=>cap t _ _ (sg j) (sg exteriorSiteD) (by
      intro E;have B:=not_live_of_label_eq j E;rw [alive] at B;contradiction))
    (fun t j l J dead a alive=>by
      have E := (active l).mp dead
      have HE : o j=Ssrc exteriorSiteD := (yes j l J).trans (congrArg Ssrc E)
      have N : Ssrc a≠Ssrc exteriorSiteD := by
        intro E;have B:=not_live_of_label_eq a E;rw [alive] at B;contradiction
      have X := xy t j _ (sg a) (by rw [HE];exact Ne.symm N)
      rwa [HE,dot_comm (Z t (Ssrc exteriorSiteD))] at X)
    (fun t j l u v JU LV du av=>by
      have E := (active u).mp du
      have HE : o j=Ssrc exteriorSiteD := (yes j u JU).trans (congrArg Ssrc E)
      have N : Ssrc v≠Ssrc exteriorSiteD := by
        intro E;have B:=not_live_of_label_eq v E;rw [av] at B;contradiction
      have X := sharp t j l (by rw [HE,yes l v LV];exact Ne.symm N)
      rwa [HE,yes l v LV,dot_comm (Z t (Ssrc exteriorSiteD))] at X)
    (fun t j l u v JU LV du dv=>eq t j l (by rw [yes j u JU,yes l v LV,(active u).mp du,(active v).mp dv]))
    (fun j=>shr _ (sg j)) gapSmall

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
