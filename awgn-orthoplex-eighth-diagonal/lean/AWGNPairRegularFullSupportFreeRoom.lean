import AWGNPairRegularSharpFamily
import AWGNPairRegularPhysicalFrameScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_le)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 3000000 in
theorem pair_regular_full_support_free_coarse {b : Nat}
    (s w LA : Nat→R) (NA α α' : Nat→Fin 2→R) (NB z β : Nat→Fin b→R)
    (c : Fin b→R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i) (βp : ∀ t i,0<β t i) (cp : ∀ i,0<c i)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (LA0 : ∀ t,0≤LA t) (N1 : ∀ t i,1≤NA t i) (NB0 : ∀ t i,0≤NB t i)
    (NAle : ∀ t i,NA t i≤LA t*α t i)
    (small : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*NA t i)) 0)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (rw : RealConverges (fun t=>s t/w t) 0) (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (rL : ∀ i,RealConverges (fun t=>w t*β t i/z t i) (c i))
    (shrB : ∀ i,RealConverges (fun t=>s t*NB t i) 0) :
    let u := fun t=>pairRegularSites (α' t) (β t)
    let N := fun t=>pairRegularSites (NA t) (NB t)
    let M := fun t=>1+finSum (β t)
    (∀ i j,NestedPairCoarseGauges s (fun t=>u t (pairRegularA i)) (fun t=>u t (pairRegularA j))
      (fun t=>N t (pairRegularA i)) (fun t=>N t (pairRegularA j))) ∧
    ∀ i,NestedFreeAtomRoom s M (fun t=>u t i) (fun t=>N t i) := by
  intro u N M
  have ⟨freeA,freeB⟩ := pair_regular_merged_free_scale s w z β c wp zp βp cp wL zL rw rz rL
  have smA := nested_profile_coarse_small_from_weighted s LA α NA
    (fun t=>le_of_lt (sp t)) LA0 (fun t i=>le_of_lt (ap t i)) am N1 small
  have pure := nested_pair_coarse_gauges_replay s (fun _=>1) LA α α' NA
    (fun _=>by grind only) ap LA0
    (fun t i=>AwgnFieldToolkit.le_trans (show (0:R)≤1 by grind only) (N1 t i))
    (fun t i=>by simpa only [Lean.Grind.Semiring.one_mul] using lo t i)
    (fun t i=>by simpa only [Lean.Grind.Semiring.one_mul] using hi t i) NAle small
  refine ⟨fun i j=>by simpa only [u,N,pairRegular_A] using pure i j,?_⟩
  refine Fin.addCases (motive:=fun i=>NestedFreeAtomRoom s M (fun t=>u t i) (fun t=>N t i)) ?_ ?_
  · intro i
    change NestedFreeAtomRoom s M (fun t=>u t (pairRegularA i)) (fun t=>N t (pairRegularA i))
    simp only [u,N,pairRegular_A]
    exact ⟨fun _=>1,fun t=>α t i,LA,(fun _=>by grind only),(fun t=>ap t i),LA0,
      (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using lo t i),(fun t=>NAle t i),smA,
      by simpa only [show ∀ x:R,x/1=x by intro x;grind only] using freeA⟩
  · intro i
    change NestedFreeAtomRoom s M (fun t=>u t (pairRegularB i)) (fun t=>N t (pairRegularB i))
    simp only [u,N,pairRegular_B]
    have H := limit_mul _ _ _ _ sL (shrB i)
    rw [AwgnFieldToolkit.zero_mul] at H
    have Heq t : s t*(s t*NB t i)=s t*s t*NB t i := by grind only
    exact ⟨fun t=>β t i,fun _=>1,fun t=>NB t i,(fun t=>βp t i),(fun _=>by grind only),(fun t=>NB0 t i),
      (fun t=>by have P:=βp t i;grind only),(fun t=>by grind only),by simpa only [Heq] using H,freeB i⟩

set_option maxHeartbeats 2700000 in
theorem pair_regular_mass_normalization {b : Nat}
    (α α' : Fin 2→R) (β : Fin b→R)
    (a1 : finSum α=1) (ap : ∀ i,0<α' i) (βp : ∀ i,0<β i)
    (lo : ∀ i,α i≤2*α' i) (hi : ∀ i,α' i≤2*α i) :
    let u := pairRegularSites α' β
    let m := 1+finSum β
    let N := finSum u
    let θ := fun i=>u i/N
    0<m ∧ 0<N ∧ (∀ i,0<u i) ∧ (∀ i,0<θ i) ∧ finSum θ=1 ∧
      ∀ i,(1/4:R)*(1/m)*u i≤θ i ∧ θ i≤4*(1/m)*u i := by
  intro u m N θ
  have pos : ∀ i,0<u i := by
    refine Fin.addCases (motive:=fun i=>0<u i) ?_ ?_
    · intro i;change 0<u (pairRegularA i);simpa only [u,pairRegular_A] using ap i
    · intro i;change 0<u (pairRegularB i);simpa only [u,pairRegular_B] using βp i
  have J : N=finSum α'+finSum β := by
    change finSum u=_
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=b)]
    change finSum (fun i=>u (pairRegularA i))+finSum (fun i=>u (pairRegularB i))=_
    simp only [u,pairRegular_A,pairRegular_B]
  have B0 : 0≤finSum β := AwgnFieldProjection.finSum_nonneg _ (fun i=>le_of_lt (βp i))
  have mp : 0<m := by dsimp [m];grind only
  have Np : 0<N := by
    have L := nonnegative_finSum_term_le u (fun i=>le_of_lt (pos i)) (pairRegularA (b:=b) 0)
    have H := pos (pairRegularA (b:=b) 0)
    dsimp [N]
    grind only
  have A := finSum_le α (fun i=>2*α' i) lo
  have B := finSum_le α' (fun i=>2*α i) hi
  rw [AwgnFieldProjection.finSum_scale,a1] at A B
  have box : m≤2*N ∧ N≤2*m := by dsimp [m];grind only
  have thetaEq : θ=(fun i=>(1/N)*u i) := by funext i;dsimp [θ];grind only
  refine ⟨mp,Np,pos,fun i=>(dual_positive_quantities_nonzero _ _ (pos i) Np).2.2.2,
    ?_,fun i=>nested_final_mass_normalization_bounds (u i) (u i) m N (pos i) mp Np (by
      have P:=pos i
      grind only) box⟩
  rw [thetaEq,AwgnFieldProjection.finSum_scale]
  exact div_mul_cancel (show N≠0 by grind only)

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
