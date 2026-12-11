import AWGNEighthRegularSpanningSelector
import AWGNSimplexCoveringCompact
import AWGNFourPairsNegativeCompactRaySixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem simplex_family_in_two_polar_normal_space_fiveSixResidual {m n f q : Nat}
    (arity : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin q)→Fin (arity i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin q)→Fin (arity i)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 4→Sigma (fun i : Fin q=>Fin (arity i)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (D : Fin 2→CentroidBlock m) (dg : ∀ a,good (D a)) (dz : ∀ a,ω (D a)=0)
    (DI : CoordinateIndependent (fun a=>v (D a)))
    (Doff : ∀ a b,a≠b→dot (v (D a)) (v (D b))≤0)
    (da : ∀ a i j,D a≠A i j) (df : ∀ a i,D a≠F i)
    (DE : ∀ i a,dot (v (A (pick i).1 (pick i).2)) (v (D a))=0)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
    let P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
    let Raw : Nat→Fin (q+f)→Fin (n+6)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i))
    let Proj : Nat→Fin (q+f)→Fin (n+6)→R := fun t=>Fin.addCases (P t) (fun i=>Z (τ t) (F i))
    let limits : Fin (q+f)→Fin (n+6)→R := fun i=>Fin.addCases (fun a=>(pk a).val) y i
    let Wgt : Fin (q+f)→R := fun i=>Fin.addCases (fun a=>(pk a).weight) (fun _ : Fin f=>1) i
    (∀ i,∃ c : Fin 2→R,(∀ a,0≤c a) ∧ limits i=(fun j=> -(coordinates (fun a=>v (D a)) c j)) ∧
      (∀ a b,c a=0→0<c b→dot (v (D a)) (v (D b))=0) ∧
      (Wgt i=0→∃ a,0<c a)) ∧
    (∀ i a,dot (v (D a)) (limits i)≤0) ∧
    (∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K) := by
  classical
  intro inv wl vl U P Raw Proj limits Wgt
  let qWt := fun t i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0
  let V := fun t i=>Z (τ t) (F i)
  let E := fun i=>v (A (pick i).1 (pick i).2)
  let SL := fun (X : Nat→R) (a : R) (H : RealConverges X a)=>limit_along_strict_steps X a H τ ts
  have gg := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have En i j : dot (W0 i) (E j)=0 := gg.2.1 _ (ag (pick j).1 (pick j).2) _
    (fun t=>inv t (A (pick j).1 (pick j).2)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (vl _ (ag (pick j).1 (pick j).2)) i
  have Yn i j : dot (W0 i) (y j)=0 := gg.2.2 _ (fg j) _ (yL j) i
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have YorthAll j i a' : dot (v (A i a')) (y j)=0 := by
    apply positive_dependency_polar_is_orthogonal (fun a=>v (A i a)) (l i) (lp i) (lz i) (y j)
    intro a
    exact projected_polar_from_diverging_anchor (fun t=>Z t (A i a)) (fun t=>Z t (F j))
      (fun t=>inv t (A i a)) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
      (by simpa only [az] using wl _ (ag i a)) (vl _ (ag i a)) (yL j)
      (fun t=>cap t _ _ (ag i a) (fg j) (Ne.symm (fd j i a)))
  have MothersAll i j a' : dot (v (A j a')) (pk i).val=0 := by
    by_cases h : i=j
    · subst j;exact (pk i).Aval a'
    · apply positive_dependency_polar_is_orthogonal (fun a=>v (A j a)) (l j) (lp j) (lz j) (pk i).val
      intro a
      rw [dot_comm]
      exact compact_polar_from_relative_scores (fun t=>U t i) (fun t=>P t i) (fun t=>Z (τ t) (A j a))
        (fun t=>qWt t i) (fun t=>inv (τ t) (A j a)) (pk i).e K (pk i).weight 0 (pk i).val (v (A j a))
        (pk i).weightL (by simpa only [az] using SL _ _ (wl _ (ag j a))) (by simp only [AwgnFieldToolkit.mul_zero])
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (pk i).eL (pk i).valL (fun k=>SL _ _ (vl _ (ag j a) k))
        (fun t=>((pk i).ext t _ (ag j a) (dis j i (Ne.symm h) a)).1)
        (fun t=>((pk i).ext t _ (ag j a) (dis j i (Ne.symm h) a)).2)
  have zW i j : dot (W0 j) (limits i)=0 := Fin.addCases (motive:=fun i=>dot (W0 j) (limits i)=0)
    (fun a=>by simpa only [limits,Fin.addCases_left] using (pk a).Wval j)
    (fun b=>by simpa only [limits,Fin.addCases_right] using Yn j b) i
  have zE i j : dot (E j) (limits i)=0 := Fin.addCases (motive:=fun i=>dot (E j) (limits i)=0)
    (fun a=>by simpa only [limits,Fin.addCases_left] using MothersAll a (pick j).1 (pick j).2)
    (fun b=>by simpa only [limits,Fin.addCases_right] using YorthAll b (pick j).1 (pick j).2) i
  have dn a i : dot (W0 i) (v (D a))=0 := gg.2.1 _ (dg a) _ (fun t=>inv t (D a))
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vl _ (dg a)) i
  have polar i a : dot (v (D a)) (limits i)≤0 := by
    refine Fin.addCases (motive:=fun i=>dot (v (D a)) (limits i)≤0) ?_ ?_ i
    · intro b
      rw [show limits (Fin.castAdd f b)=(pk b).val by simp only [limits,Fin.addCases_left],dot_comm]
      exact compact_polar_from_relative_scores (fun t=>U t b) (fun t=>P t b) (fun t=>Z (τ t) (D a))
        (fun t=>qWt t b) (fun t=>inv (τ t) (D a)) (pk b).e K (pk b).weight 0 (pk b).val (v (D a))
        (pk b).weightL (by simpa only [dz] using SL _ _ (wl _ (dg a))) (by simp only [AwgnFieldToolkit.mul_zero])
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (pk b).eL (pk b).valL (fun k=>SL _ _ (vl _ (dg a) k))
        (fun t=>((pk b).ext t _ (dg a) (da a b)).1)
        (fun t=>((pk b).ext t _ (dg a) (da a b)).2)
    · intro b
      rw [show limits (Fin.natAdd q b)=y b by simp only [limits,Fin.addCases_right]]
      exact projected_polar_from_diverging_anchor (fun t=>Z t (D a)) (fun t=>Z t (F b))
        (fun t=>inv t (D a)) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
        (by simpa only [dz] using wl _ (dg a)) (vl _ (dg a)) (yL b) (fun t=>cap t _ _ (dg a) (fg b) (df a b))
  let Head := joinVectors W0 E
  have HI := AwgnFieldProjection.independent_orthogonal_join W0 E gg.1 EI En
  have Hn i a : dot (Head i) (v (D a))=0 := by
    refine Fin.addCases (motive:=fun i=>dot (Head i) (v (D a))=0) ?_ ?_ i
    · intro j;simpa only [Head,joinVectors,Fin.addCases_left] using dn a j
    · intro j;simpa only [Head,joinVectors,Fin.addCases_right] using DE j a
  have Zn i j : dot (Head j) (limits i)=0 := by
    refine Fin.addCases (motive:=fun j=>dot (Head j) (limits i)=0) ?_ ?_ j
    · intro j;simpa only [Head,joinVectors,Fin.addCases_left] using zW i j
    · intro j;simpa only [Head,joinVectors,Fin.addCases_right] using zE i j
  have family i : ∃ c : Fin 2→R,(∀ a,0≤c a) ∧ limits i=(fun j=> -(coordinates (fun a=>v (D a)) c j)) ∧
      (∀ a b,c a=0→0<c b→dot (v (D a)) (v (D b))=0) ∧ (Wgt i=0→∃ a,0<c a) := by
    obtain ⟨c,c0,eq,sep⟩ := ambient_full_polar_negative_cone (h:=n+4) (d:=2) Head HI
      (fun a=>v (D a)) DI Hn Doff (limits i) (Zn i) (polar i)
    refine ⟨c,c0,eq,sep,?_⟩
    intro wz
    by_cases positive : ∃ a,0<c a
    · exact positive
    · exfalso
      have C0 a : c a=0 := by
        have H := c0 a
        have N : ¬0<c a := fun h=>positive ⟨a,h⟩
        grind only
      have l0 : limits i=(fun _=>0) := by
        rw [eq]
        funext j
        simp only [coordinates,C0,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
        grind only
      revert wz l0
      refine Fin.addCases (motive:=fun i=>Wgt i=0→limits i=(fun _=>0)→False) ?_ ?_ i
      · intro a wa la
        have w : (pk a).weight=0 := by simpa only [Wgt,Fin.addCases_left] using wa
        have l : (pk a).val=(fun _=>0) := by simpa only [limits,Fin.addCases_left] using la
        have M := (pk a).mass
        rw [w,l] at M
        have V : coordSize (fun _ : Fin (n+6)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
        rw [V] at M
        grind only
      · intro a H _
        have J : (1:R)=0 := by simpa only [Wgt,Fin.addCases_right] using H
        grind only
  have Rel i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j))
      (fun t=>dot (Proj t i) (Proj t j)) K) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RelativeScoreTail
        (fun t=>dot (Raw t (Fin.castAdd f a)) (Raw t j)) (fun t=>dot (Proj t (Fin.castAdd f a)) (Proj t j)) K) ?_ ?_ j
      · intro b ne
        have hba : b≠a := fun H=>ne (congrArg (Fin.castAdd f) H.symm)
        have Rx := covering_simplex_relative_cross (pk a) (pk b) (ag b) (dis b a hba) fr.2.1
        simpa only [Raw,Proj,Fin.addCases_left] using Rx
      · intro b _
        simpa only [Raw,Proj,Fin.addCases_left,Fin.addCases_right] using
          covering_simplex_external_relative (pk a) (F b) (fg b) (fd b a)
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd q a≠j→RelativeScoreTail
        (fun t=>dot (Raw t (Fin.natAdd q a)) (Raw t j)) (fun t=>dot (Proj t (Fin.natAdd q a)) (Proj t j)) K) ?_ ?_ j
      · intro b _
        simpa only [Raw,Proj,Fin.addCases_left,Fin.addCases_right] using relative_score_tail_swap_dot _ _ _ _ K
          (covering_simplex_external_relative (pk b) (F a) (fg a) (fd a b))
      · intro b ne
        have H : ∀ t,dot (V t a) (V t b)≤K :=
          fun t=>cap _ _ _ (fg a) (fg b) (fun e=>ne (congrArg (Fin.natAdd q) (fi e)))
        have T : RelativeScoreTail (fun t=>dot (V t a) (V t b)) (fun t=>dot (V t a) (V t b)) K :=
          ⟨H,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,limit_const 0,limit_const 0,
            fun t=>by unfold realAbs;split <;> grind only⟩
        simpa only [Raw,Proj,V,Fin.addCases_right] using T
  exact ⟨family,polar,Rel⟩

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
