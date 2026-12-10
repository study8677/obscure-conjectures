import AWGNPairRegularPriorEntries

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel)

set_option maxHeartbeats 13000000 in
theorem pair_regular_historical_physical_packet {r b d : Nat}
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (S : Fin r→Fin b) (Si : Function.Injective S)
    (s w LA : Nat→R) (α α' : Nat→Fin 2→R) (β βhat z : Nat→Fin b→R)
    (K : R) (D aDef : Fin b→R) (v : Fin b→Fin d→R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (am : ∀ t,finSum (α t)=1)
    (β0 : ∀ t i,0≤β t i) (bp : ∀ t i,0<βhat t i) (ble : ∀ t i,β t i≤βhat t i)
    (bE : ∀ t i,βhat t (S i)=β t (S i)) (mask : ∀ t i,(∀ j,S j≠i)→β t i=0)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (Dp : ∀ i,0<D i) (LA0 : ∀ t,0≤LA t)
    (major : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (cap : ∀ t i j,dot (A t i) (B t j)≤K)
    (AB : ∀ j,RealConverges (fun t=>w t*z t j*(K-dot (coordinates (A t) (α t)) (B t j))) (aDef j))
    (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (vL : ∀ i j,RealConverges (fun t=>z t i*B t i j) (v i j))
    (ra : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (βL : ∀ i,RealConverges (fun t=>w t*βhat t i/z t i) (D i))
    (bN : ∀ t i,z t i*centroidRawProfile (B t i)=1) :
    let Input := fun t=>pairRegularSites (A t) (B t)
    let N := fun t=>finSum (pairRegularSites (α' t) (β t))
    let g := fun t=>w t*N t
    let η := fun t i=>pairRegularSites (α' t) (β t) (pairSupportIn S i)/N t
    let X := fun t i=>Input t (pairSupportIn S i)
    let P := fun t i=>centroidRawProfile (X t i)
    (∀ t,0<N t) ∧ (∀ t i,0<η t i) ∧ (∀ t,finSum (η t)=1) ∧
    RealConverges (fun t=>s t/w t) 0 ∧ RealConverges (fun t=>s t*N t) 0 ∧
    (∀ i,RealConverges (fun t=>s t/(g t*η t i)) 0) ∧
    (∀ t i,g t*η t (pairRegularA i)=w t*α' t i) ∧
    (∀ i,RealConverges (fun t=>g t*η t (pairRegularB i)/z t (S i)) (D (S i))) ∧
    (∀ t,coordinates (X t) (η t)=coordinates (Input t)
      (fun i=>pairRegularSites (α' t) (β t) i/N t)) ∧
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>η t i) (fun t=>η t j) (fun t=>P t i) (fun t=>P t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>η t i) (fun t=>η t j) (fun t=>K-dot (X t i) (X t j)))) ∧
    (∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,P t i≤M t*(N t*η t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*P t i=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ RealConverges (fun t=>g t*η t i/z' t) C)) := by
  intro Input N g η X P
  let full := fun t i=>pairRegularSites (α' t) (β t) i/N t
  let ref := fun t i=>pairRegularSites (α' t) (βhat t) i/N t
  have fr t := pair_regular_masked_normalization (α t) (α' t) (β t) (βhat t) (am t) (ap' t) (β0 t)
    (bp t) (ble t) (lo t) (hi t)
  have Np t := (fr t).1
  have eq t i : g t*η t i=w t*pairRegularSites (α' t) (β t) (pairSupportIn S i) := by
    have C := div_mul_cancel (a:=pairRegularSites (α' t) (β t) (pairSupportIn S i))
      (show N t≠0 by have H:=Np t;grind only)
    dsimp [g,η]
    grind only
  have eqU t i : ref t (pairSupportIn S i)=η t i := by
    refine Fin.addCases (motive:=fun i=>ref t (pairSupportIn S i)=η t i) ?_ ?_ i
    · intro i;change ref t (pairSupportIn S (pairRegularA i))=η t (pairRegularA i)
      simp only [ref,η,pair_support_in_left,pairRegular_A]
    · intro i;change ref t (pairSupportIn S (pairRegularB i))=η t (pairRegularB i)
      simp only [ref,η,pair_support_in_right,pairRegular_B,bE]
  have ze t i (h : ∀ j,pairSupportIn S j≠i) : full t i=0 := by
    revert h
    refine Fin.addCases (motive:=fun i=>(∀ j,pairSupportIn S j≠i)→full t i=0) ?_ ?_ i
    · intro i h
      exact False.elim (h (pairRegularA i) (pair_support_in_left S i))
    · intro i h
      have z : ∀ j,S j≠i := fun j y=>h (pairRegularB j) ((pair_support_in_right S j).trans (congrArg pairRegularB y))
      change full t (pairRegularB i)=0
      simp only [full,pairRegular_B,mask t i z]
      grind only
  have ext t : full t=extendRegularWeight (pairSupportIn S) (η t) := by
    funext i
    by_cases H : ∃ j,i=pairSupportIn S j
    · obtain ⟨j,rfl⟩ := H
      exact (extend_regular_weight_at_active _ (pair_support_in_injective S Si) (η t) j).symm
    · have h : ∀ j,pairSupportIn S j≠i := fun j e=>H ⟨j,e.symm⟩
      rw [ze t i h,extend_regular_weight_at_inactive _ _ _ h]
  have Ueq t : coordinates (X t) (η t)=coordinates (Input t) (full t) := by
    rw [ext]
    exact (extend_regular_weight_coordinates (pairSupportIn S) (η t) (Input t)).symm
  have am' t : finSum (η t)=1 := by
    have U := extend_regular_weight_coordinates (d:=1) (pairSupportIn S) (η t) (fun _ _=>1)
    rw [←ext] at U
    have Q := congrFun U 0
    have E : finSum (full t)=finSum (η t) := by simpa only [coordinates,Lean.Grind.Semiring.mul_one] using Q
    exact E.symm.trans (fr t).2.2.2.2.2.2.2.2
  have sW : RealConverges (fun t=>s t/w t) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>w t*α t 0) w 1
      (fun t=>le_of_lt (sp t)) (fun t=>mul_pos (wp t) (ap t 0)) wp (by grind only) ?_ (ra 0)
    intro t
    have U := nonnegative_finSum_term_le (α t) (fun i=>le_of_lt (ap t i)) 0
    rw [am t] at U
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U (le_of_lt (wp t))
    grind only
  have fa := (pair_regular_merged_free_scale s w z βhat D wp zp bp Dp wL zL sW rz βL).1
  have sN : RealConverges (fun t=>s t*N t) 0 := by
    have C := dual_scale_const_limit _ 2 fa
    apply scaled_bound_limit_zero _ _ C (fun t=>mul_nonneg (le_of_lt (sp t)) (le_of_lt (Np t)))
    intro t
    have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (fr t).2.2.1 (le_of_lt (sp t))
    grind only
  have ac t i : g t*η t (pairRegularA i)=w t*α' t i := by
    simpa only [pair_support_in_left,pairRegular_A] using eq t (pairRegularA i)
  have bc t i : g t*η t (pairRegularB i)=w t*βhat t (S i) := by
    simpa only [pair_support_in_right,pairRegular_B,bE] using eq t (pairRegularB i)
  have cal i : RealConverges (fun t=>w t*β t (S i)/z t (S i)) (D (S i)) := by
    simpa only [bE] using βL (S i)
  have ⟨hp,rr⟩ := pair_regular_prior_active_gauge_rooms S s w α α' β z (fun i=>D (S i))
    (fun t=>le_of_lt (sp t)) wp zp ap ap' (fun t i=>by rw [←bE];exact bp _ _)
    (fun i=>Dp _) lo Np ra rz cal
  let Y := fun t i=>centroidRawProfile (Input t i)
  have co : ∀ i j,NestedPairCoarseGauges s (fun t=>pairRegularSites (α' t) (βhat t) (pairRegularA i))
      (fun t=>pairRegularSites (α' t) (βhat t) (pairRegularA j))
      (fun t=>Y t (pairRegularA i)) (fun t=>Y t (pairRegularA j)) := by
    have H := nested_pair_coarse_gauges_replay s (fun _=>1) LA α α' (fun t i=>centroidRawProfile (A t i))
      (fun _=>by grind only) ap LA0 (fun _ _=>centroid_raw_profile_nonneg _)
      (fun t i=>by simpa only [Lean.Grind.Semiring.one_mul] using lo t i)
      (fun t i=>by simpa only [Lean.Grind.Semiring.one_mul] using hi t i) major shr
    simpa only [Y,Input,pairRegular_A] using H
  have sh := pair_regular_full_support_sharp A B α α' z βhat s w K D aDef v ap ap' bp wp zp Dp am lo hi cap AB zL vL ra rz βL
  have entry := pair_regular_masked_prior_active_entries S Si s N (fun t=>pairRegularSites (α' t) (βhat t)) Y Input K Np co sh
  refine ⟨Np,hp,am',sW,sN,rr,ac,(fun i=>by simpa only [bc] using βL (S i)),Ueq,?_,?_⟩
  · intro i j ne
    have H := entry i j ne
    change (NestedPairCoarseGauges s (fun t=>ref t (pairSupportIn S i)) (fun t=>ref t (pairSupportIn S j))
      (fun t=>P t i) (fun t=>P t j)) ∨ (NestedDirectedSharpGauges s
      (fun t=>ref t (pairSupportIn S i)) (fun t=>ref t (pairSupportIn S j)) (fun t=>K-dot (X t i) (X t j))) at H
    simpa only [eqU] using H
  · intro i
    have small := nested_profile_coarse_small_from_weighted s LA α (fun t i=>centroidRawProfile (A t i))
      (fun t=>le_of_lt (sp t)) LA0 (fun t i=>le_of_lt (ap t i)) am
      (fun t i=>site_profile_ge_one (fun _ : Fin 1=>A t i) 0) shr
    refine Fin.addCases (motive:=fun i=>(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,P t i≤M t*(N t*η t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*P t i=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ RealConverges (fun t=>g t*η t i/z' t) C)) ?_ ?_ i
    · intro i
      left
      refine ⟨fun t=>2*LA t,fun t=>mul_nonneg (by grind only) (LA0 t),?_,?_⟩
      · intro t
        change P t (pairRegularA i)≤2*LA t*(N t*η t (pairRegularA i))
        have pp : P t (pairRegularA i)=centroidRawProfile (A t i) := by
          simp only [P,X,Input,pair_support_in_left,pairRegular_A]
        have e : N t*η t (pairRegularA i)=α' t i := by
          have C := div_mul_cancel (a:=α' t i) (show N t≠0 by have H:=Np t;grind only)
          simp only [η,pair_support_in_left,pairRegular_A];grind only
        rw [pp,e]
        have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (lo t i) (LA0 t)
        exact AwgnFieldToolkit.le_trans (major t i) (by grind only)
      · have E t : s t*s t*(2*LA t)=2*(s t*s t*LA t) := by grind only
        simpa only [E] using dual_scale_const_limit _ 2 small
    · intro i
      right
      refine ⟨fun t=>z t (S i),D (S i),Dp _,fun t=>zp _ _,?_,rz (S i),?_⟩
      · intro t
        change z t (S i)*P t (pairRegularB i)=1
        simpa only [P,X,Input,pair_support_in_right,pairRegular_B] using bN t (S i)
      · change RealConverges (fun t=>g t*η t (pairRegularB i)/z t (S i)) (D (S i))
        simpa only [bc] using βL (S i)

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
