import AWGNPairRegularPhysicalFrameScores
import AWGNMultistageRegularPhysicalEntries

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 2600000 in
theorem multistage_regular_raw_scores_from_physical_frame {m n d k a : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (Ssrc : Fin a→CentroidBlock m)
    (sg : ∀ i,good (Ssrc i)) (dist : ∀ i j,i≠j→Ssrc i≠Ssrc j)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠Ssrc j)
    (coverage : ∀ i,(∀ j,o i≠Ssrc j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s : Nat→R) (K H Q C G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (u θ : Nat→Fin a→R) (L : Nat→R) (K0 : 0≤K)
    (sp : ∀ t,0<s t) (Lp : ∀ t,0<L t) (sL : RealConverges s 0)
    (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i) (mass : ∀ t,finSum (θ t)=1)
    (tDef : ∀ t i,θ t i=u t i/L t) :
    let X := fun t i=>Z t (Ssrc i)
    let N := fun t i=>centroidRawProfile (X t i)
    let hW := frame.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (X t) (θ t)
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j)))) →
    (∀ i,RealConverges (fun t=>s t*s t*s t*N t i/θ t i) 0) →
    (∀ t,orthogonalResidual (W t) (hW t) (U t)=(fun _=>0)) →
    ∀ i,RealConverges (fun t=>dot (U t) (Z t (F i))) 0 := by
  classical
  intro X N hW U pack freer bal i
  obtain ⟨shr,s0,H0,Q0,C0,G0,og,hi,_,ow,eq,coarse,xc,sm,sharp,xy,cap⟩ := frame
  let owner : Fin n→Option (Fin a) := fun i=>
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
  obtain ⟨B,Bp,Bb⟩ := moving_owner_finite_receiver_uniform_dot W W0 (fun t=>Z t (F i)) (f i) WL (fl i)
  let Nw := fun t r=>centroidRawProfile (Z t (o r))
  have nws t r j (I : owner r=some j) : Nw t r=N t j := by
    dsimp [Nw,N,X]
    rw [yes r j I]
  have nwf t r (I : owner r=none) : Nw t r≤M := by
    obtain ⟨j,E⟩ := coverage r (no r I)
    dsimp [Nw]
    rw [E]
    exact Mb t j
  have weighted j : RealConverges (fun t=>s t*N t j*θ t j) 0 := by
    apply scaled_bound_limit_zero _ _ (shr _ (sg j))
    · intro t
      exact mul_nonneg (mul_nonneg (le_of_lt (sp t)) (centroid_raw_profile_nonneg _)) (le_of_lt (tp t j))
    · intro t
      have H := nonnegative_finSum_term_le (θ t) (fun l=>le_of_lt (tp t l)) j
      rw [mass t] at H
      have XX := mul_le_mul_of_nonneg_left H (mul_nonneg (le_of_lt (sp t)) (centroid_raw_profile_nonneg (Z t (Ssrc j))))
      dsimp only [N,X] at *
      grind only
  have E := multistage_regular_physical_entry_limits W X owner s u θ N Nw L H Q G C M K H0 Q0 G0 C0
    (le_of_lt Mp) sp Lp up tp tDef (fun t j=>centroid_raw_profile_nonneg _) (fun t j=>centroid_raw_profile_nonneg _)
    nws nwf coarse ?_ ?_ ?_ sL (fun j=>shr _ (sg j)) weighted pack freer
  · apply nested_entry_limits_exact_residual_raw_score W hW X (fun t=>Z t (F i)) owner s θ
      K C B K0 C0 (le_of_lt Bp) sp tp mass
      (fun t j=>cap t _ _ (sg j) (fg i) (Ne.symm (fd i j))) ?_ (fun t j _=>by rw [dot_comm];exact Bb t j)
      E.1 E.2 (fun t j=>congrFun (bal t) j)
    intro t j l H
    have hn : o j≠F i := by rw [yes j l H];exact Ne.symm (fd i l)
    have P := xy t j (F i) (fg i) hn
    rwa [yes j l H] at P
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
