import AWGNEighthSpanningRegularCompact
import AWGNPairCoveringOverlapScores
import AWGNThirdAntipodalClosesProbedMerge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem two_pairs_two_regular_compact_polar_geometry {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 2→CentroidBlock m) (dg : ∀ k,good (D k)) (dz : ∀ k,ω (D k)=0)
    (da : ∀ k i j,D k≠A i j) (df : ∀ k i,D k≠F i)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+4)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
    let P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
    let Raw : Nat→Fin (2+f)→Fin (n+4)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i))
    let Proj : Nat→Fin (2+f)→Fin (n+4)→R := fun t=>Fin.addCases (P t) (fun i=>Z (τ t) (F i))
    let limits : Fin (2+f)→Fin (n+4)→R := fun i=>Fin.addCases (fun a=>(pk a).val) y i
    (∀ i j,dot (W0 j) (limits i)=0) ∧
    (∀ i j,dot (v (A j 0)) (limits i)=0) ∧
    (∀ j i,dot (v (D j)) (limits i)≤0) ∧ (∀ j i,dot (W0 i) (v (D j))=0) ∧
    (∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K) := by
  classical
  intro inv wl vl U P Raw Proj limits
  let q := fun t i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0
  let V := fun t i=>Z (τ t) (F i)
  let E := fun i=>v (A i 0)
  let SL := fun (X : Nat→R) (a : R) (H : RealConverges X a)=>limit_along_strict_steps X a H τ ts
  have gg := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have Yn i j : dot (W0 i) (y j)=0 := gg.2.2 _ (fg j) _ (yL j) i
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have Yorth j i : dot (E i) (y j)=0 := by
    apply positive_dependency_polar_is_orthogonal (fun a=>v (A i a)) (l i) (lp i) (lz i) (y j)
    intro a
    exact projected_polar_from_diverging_anchor (fun t=>Z t (A i a)) (fun t=>Z t (F j))
      (fun t=>inv t (A i a)) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
      (by simpa only [az] using wl _ (ag i a)) (vl _ (ag i a)) (yL j)
      (fun t=>cap t _ _ (ag i a) (fg j) (Ne.symm (fd j i a)))
  have Mothers i j : dot (E j) (pk i).val=0 := by
    by_cases h : i=j
    · subst j;exact (pk i).Aval
    · apply positive_dependency_polar_is_orthogonal (fun a=>v (A j a)) (l j) (lp j) (lz j) (pk i).val
      intro a
      rw [dot_comm]
      exact compact_polar_from_relative_scores (fun t=>U t i) (fun t=>P t i) (fun t=>Z (τ t) (A j a))
        (fun t=>q t i) (fun t=>inv (τ t) (A j a)) (pk i).e K (pk i).weight 0 (pk i).val (v (A j a))
        (pk i).weightL (by simpa only [az] using SL _ _ (wl _ (ag j a))) (by simp only [AwgnFieldToolkit.mul_zero])
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (pk i).eL (pk i).valL (fun k=>SL _ _ (vl _ (ag j a) k))
        (fun t=>((pk i).ext t _ (ag j a) (dis j i (Ne.symm h) a)).1)
        (fun t=>((pk i).ext t _ (ag j a) (dis j i (Ne.symm h) a)).2)
  have zW i j : dot (W0 j) (limits i)=0 := Fin.addCases (motive:=fun i=>dot (W0 j) (limits i)=0)
    (fun a=>by simpa only [limits,Fin.addCases_left] using (pk a).Wval j)
    (fun b=>by simpa only [limits,Fin.addCases_right] using Yn j b) i
  have zE i j : dot (E j) (limits i)=0 := Fin.addCases (motive:=fun i=>dot (E j) (limits i)=0)
    (fun a=>by simpa only [limits,Fin.addCases_left] using Mothers a j)
    (fun b=>by simpa only [limits,Fin.addCases_right] using Yorth b j) i
  have DR j i : dot (W0 i) (v (D j))=0 :=
    gg.2.1 _ (dg j) _ (fun t=>inv t (D j))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vl _ (dg j)) i
  have polD j i : dot (v (D j)) (limits i)≤0 := by
    refine Fin.addCases (motive:=fun i=>dot (v (D j)) (limits i)≤0) ?_ ?_ i
    · intro a
      simp only [limits,Fin.addCases_left]
      rw [dot_comm]
      exact compact_polar_from_relative_scores (fun t=>U t a) (fun t=>P t a) (fun t=>Z (τ t) (D j))
        (fun t=>q t a) (fun t=>inv (τ t) (D j)) (pk a).e K (pk a).weight 0 (pk a).val (v (D j))
        (pk a).weightL (by simpa only [dz] using SL _ _ (wl _ (dg j))) (by simp only [AwgnFieldToolkit.mul_zero])
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (pk a).eL (pk a).valL (fun k=>SL _ _ (vl _ (dg j) k))
        (fun t=>((pk a).ext t _ (dg j) (da j a)).1)
        (fun t=>((pk a).ext t _ (dg j) (da j a)).2)
    · intro b
      simp only [limits,Fin.addCases_right]
      exact projected_polar_from_diverging_anchor (fun t=>Z t (D j)) (fun t=>Z t (F b))
        (fun t=>inv t (D j)) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
        (by simpa only [dz] using wl _ (dg j)) (vl _ (dg j)) (yL b)
        (fun t=>cap _ _ _ (dg j) (fg b) (df j b))
  have Rel i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j))
      (fun t=>dot (Proj t i) (Proj t j)) K) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RelativeScoreTail
        (fun t=>dot (Raw t (Fin.castAdd f a)) (Raw t j)) (fun t=>dot (Proj t (Fin.castAdd f a)) (Proj t j)) K) ?_ ?_ j
      · intro b ne
        have hba : b≠a := fun H=>ne (congrArg (Fin.castAdd f) H.symm)
        have Rx := covering_pair_relative_cross (pk a) (pk b) (ag b) (dis b a hba) fr.2.1
        simpa only [Raw,Proj,Fin.addCases_left] using Rx
      · intro b _
        simpa only [Raw,Proj,Fin.addCases_left,Fin.addCases_right] using
          covering_pair_external_relative (pk a) (F b) (fg b) (fd b a)
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd 2 a≠j→RelativeScoreTail
        (fun t=>dot (Raw t (Fin.natAdd 2 a)) (Raw t j)) (fun t=>dot (Proj t (Fin.natAdd 2 a)) (Proj t j)) K) ?_ ?_ j
      · intro b _
        simpa only [Raw,Proj,Fin.addCases_left,Fin.addCases_right] using relative_score_tail_swap_dot _ _ _ _ K
          (covering_pair_external_relative (pk b) (F a) (fg a) (fd a b))
      · intro b ne
        have H : ∀ t,dot (V t a) (V t b)≤K :=
          fun t=>cap _ _ _ (fg a) (fg b) (fun e=>ne (congrArg (Fin.natAdd 2) (fi e)))
        have T : RelativeScoreTail (fun t=>dot (V t a) (V t b)) (fun t=>dot (V t a) (V t b)) K :=
          ⟨H,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,limit_const 0,limit_const 0,
            fun t=>by unfold realAbs;split <;> grind only⟩
        simpa only [Raw,Proj,V,Fin.addCases_right] using T
  exact ⟨zW,zE,polD,DR,Rel⟩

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
