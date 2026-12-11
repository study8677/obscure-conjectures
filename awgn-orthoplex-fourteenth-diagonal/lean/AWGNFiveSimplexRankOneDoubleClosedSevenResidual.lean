import AWGNFourteenthFivePairSelectors
import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNTenthActualFourPairsEnergy
import AWGNDualCenteredPhysicalSimplexMergeSevenResidual
import AWGNIndependentOrthogonalCons
import AWGNTenthFullSupportClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem five_simplex_rank_one_double_closed_sevenResidual {m n f : Nat}
    (ar : Fin 5→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin 5)→Fin (ar i+1)→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ x y,A i x≠A j y)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fd : ∀ i j l,F i≠A j l)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin 5)→Fin (ar i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (A i) s K H Q S G fr v (pk i)))
    (x : Fin (n+7)→R) (xp : 0<dot x x) (c : Fin 5→R)
    (u w : Fin 5) (uw : u≠w) (uz : (pk u).weight=0) (wz : (pk w).weight=0)
    (neg : c u*c w<0) (vals : ∀ i j,(pk i).val j=c i*x j)
    (oth : ∀ i,i≠u→i≠w→0<(pk i).weight ∧ ∀ j,(pk i).val j=0)
    (ti : ∀ i,CoordinateIndependent (fun j : Fin (ar i)=>v (A i j.succ)))
    (to : ∀ i j,i≠j→∀ (a : Fin (ar i)) (b : Fin (ar j)),dot (v (A i a.succ)) (v (A j b.succ))=0)
    (xo : ∀ i (j : Fin (ar i)),dot x (v (A i j.succ))=0)
    (span : ∀ y : Fin (n+7)→R,(∀ i,dot (W0 i) y=0) →
      (∀ i (j : Fin (ar i)),dot (v (A i j.succ)) y=0) → dot x y=0→y=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let ix := spare_three_of_fiveSevenResidual u w
    ∃ σ,StrictSteps σ ∧
      ∃ θ : Nat→Fin ((ar u+1)+(ar w+1))→R,(∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((3+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (Fin.addCases (A u) (A w) i)) (θ t))
        (Fin.addCases (m:=3) (fun j=>coordinates (fun i=>Z (σ t) (A (ix j) i)) ((pk (ix j)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro inv invL vL ix
  have ku j : ix j≠u := (spare_three_of_five_validSevenResidual u w j uw).1
  have kw j : ix j≠w := (spare_three_of_five_validSevenResidual u w j uw).2
  have ixI : Function.Injective ix := fun i j h=>spare_three_of_five_injectiveSevenResidual u w i j uw h
  obtain ⟨RU⟩ := ready u uz
  obtain ⟨RW⟩ := ready w wz
  obtain ⟨ratio,rp,rc,nz⟩ := opposed_line_positive_convex_ratio x (c u) (c w) neg
  have rv j : (pk u).val j+ratio*(pk w).val j=0 := by simp only [vals,rc]
  let U := fun j : Fin (ar u)=>v (A u j.succ)
  let V := fun j : Fin (ar w)=>v (A w j.succ)
  let E := joinVectors U V
  have EI : CoordinateIndependent E :=
    AwgnFieldProjection.independent_orthogonal_join U V (ti u) (ti w) (to u w uw)
  have wv : (pk w).val=(fun j=>c w*x j) := funext (vals w)
  have sx : 0<c w*c w := by
    by_cases H : 0<c w
    · exact AwgnFieldToolkit.mul_pos H H
    · have hz : 0< -(c w) := by grind only
      have P := AwgnFieldToolkit.mul_pos hz hz
      grind only
  have ppos : 0<dot (pk w).val (pk w).val := by
    rw [wv,dot_scale_left_real,dot_scale_right_real]
    have P := AwgnFieldToolkit.mul_pos sx xp
    grind only
  have po j : dot (pk w).val (E j)=0 := by
    rw [wv,dot_scale_left_real]
    have O : dot x (E j)=0 := Fin.addCases (motive:=fun j=>dot x (E j)=0)
      (fun i=>by simpa only [E,joinVectors,Fin.addCases_left] using xo u i)
      (fun i=>by simpa only [E,joinVectors,Fin.addCases_right] using xo w i) j
    rw [O,AwgnFieldToolkit.mul_zero]
  have pi := independent_orthogonal_cons (pk w).val E ppos EI po
  let C : (j : Fin 3)→Fin (ar (ix j)+1)→CentroidBlock m := fun j=>A (ix j)
  have pcspan (y : Fin (n+7)→R) (yw : ∀ i,dot (W0 i) y=0) (yo : ∀ i,dot (Fin.cases (pk w).val E i) y=0)
      (yc : ∀ (i : Fin 3) j,dot (v (C i j)) y=0) : y=(fun _=>0) := by
    apply span y yw ?_ ?_
    · intro i
      rcases spare_three_of_five_coversSevenResidual u w i uw with h|h|⟨j,h⟩
      · subst i
        intro j
        simpa only [Fin.cases_succ,E,joinVectors,Fin.addCases_left,U] using yo (Fin.castAdd (ar w) j).succ
      · subst i
        intro j
        simpa only [Fin.cases_succ,E,joinVectors,Fin.addCases_right,V] using yo (Fin.natAdd (ar u) j).succ
      · subst i
        exact fun a=>yc j a.succ
    · have H := yo 0
      have E' : dot (pk w).val y=c w*dot x y := by rw [wv,dot_scale_left_real]
      change dot (pk w).val y=0 at H
      rw [E'] at H
      have K := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
      have S := congrArg (fun z:R=>z*(1/c w)) H
      grind only
  obtain ⟨σ,ss,θ,θ0,θ1,ed⟩ := dual_centered_physical_simplex_target_edges_sevenResidual (fun j : Fin 3=>ar (ix j))
    W W0 WL Z o good s K H Q S G K0 sp fr (A u) (A w) C (ag u) (ag w) (fun j=>ag (ix j))
    (fin_join_injective_disjoint _ _ (ai u) (ai w) (dis u w uw))
    (fun j=>dis _ _ (ku j)) (fun j=>dis _ _ (kw j)) (fun i j ne=>dis _ _ (fun h=>ne (ixI h)))
    v ω (fun j=>az (ix j)) (pk u) (pk w) (fun j=>pk (ix j)) RU RW F fg (fun i=>fd i u) (fun i=>fd i w) (fun i j=>fd i (ix j))
    F0 (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j)) ratio rp rv uz wz (fun j=>(oth (ix j) (ku j) (kw j)).1)
    (fun j=>(oth (ix j) (ku j) (kw j)).2) pi pcspan invL vL
  exact ⟨σ,ss,θ,θ0,θ1,ed⟩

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
