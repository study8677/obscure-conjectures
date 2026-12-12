import AWGNTwoPolarSupportsSevenResidual
import AWGNFullTailRankTwoGuardRoutesSeven
import AWGNSimplexWithGuardFamilyTargetsSeven
import AWGNFourteenthFullSupportClosedSevenResidual
import AWGNOmitFamilyIndex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8500000 in
theorem full_tail_two_guard_full_support_reduction_seven {m n f q : Nat} (a : Fin (q+1)→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin (q+1))→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v) (fa : ∀ i j u,F i≠A j u)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin (q+1))→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 5→Sigma (fun i : Fin (q+1)=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (D : Fin 2→CentroidBlock m) (di : Function.Injective D) (dg : ∀ a,good (D a)) (dz : ∀ a,ω (D a)=0)
    (DI : CoordinateIndependent (fun a=>v (D a))) (dp : ∀ a,0<dot (v (D a)) (v (D a)))
    (off : ∀ a b,a≠b→dot (v (D a)) (v (D b))≤0)
    (da : ∀ a i j,D a≠A i j) (df : ∀ a i,D a≠F i)
    (DE : ∀ i j a,dot (v (A i j)) (v (D a))=0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ai : ∀ i,Function.Injective (A i))
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)))
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good
      (A i) s K H Q S G fr v (pk i)))
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((pk i).α t)
    let M := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
    let x : Fin (q+1+f)→Fin (n+7)→R := Fin.addCases (fun i=>(pk i).val) y
    let g : Fin (q+1+f)→R := Fin.addCases (fun i=>(pk i).weight) (fun _ : Fin f=>(1:R))
    (HasTargetDotEdges (q+1+f) M) ∨
    (∃ i,let ix := omitFamilyIndex i
      ∃ σ,StrictSteps σ ∧ ∃ θ : Nat→Fin ((a i+1)+2)→R,(∀ t j,0≤θ t j) ∧ (∀ t,finSum (θ t)=1) ∧
        HasTargetDotEdges ((q+f)+1) (fun t=>Fin.cases
          (coordinates (fun j=>Z (σ t) (Fin.addCases (A i) D j)) (θ t))
          (Fin.addCases (fun j=>coordinates (fun k=>Z (σ t) (A (ix j) k)) ((pk (ix j)).α (σ t))) (fun i=>Z (σ t) (F i))))) ∨
    (∃ b : Fin (q+1+f)→Fin 2→R,
      (∀ i a,0≤b i a) ∧ (∀ i,x i=(fun j=> -(coordinates (fun a=>v (D a)) (b i) j))) ∧
      (∀ i a a',b i a=0→0<b i a'→dot (v (D a)) (v (D a'))=0) ∧
      (∀ i,g i=0→∃ a,0<b i a) ∧
      ((∃ r,g r=0 ∧ (∃ a,b r a=0) ∧ (∀ j,j≠r→0<g j) ∧
        (∀ j,j≠r→∀ a,0<b r a→dot (v (D a)) (x j)=0)) ∨
        ∃ r r',r≠r' ∧ g r=0 ∧ g r'=0 ∧ dot (v (D 0)) (v (D 1))=0 ∧
          (∀ a,0<b r a→b r' a=0) ∧ (∀ i,i≠r→i≠r'→0<g i ∧ x i=(fun _=>0)))) := by
  classical
  intro inv iw iv U M x g
  obtain ⟨c,c0,ce,sep,supp,path⟩ := full_tail_rank_two_guard_routes_seven a W W0 WL Z o good s K H Q S G fr
    A ag F fg fi aa fa ω v az l lp lz pick EI D dg dz DI dp off da df
    (fun i a=>DE (pick i).1 (pick i).2 a) id (fun t=>Nat.lt_succ_self t) pk y yL iw iv
  rcases path with ed|⟨r,rz,gp,perp⟩|two
  · exact Or.inl ed
  · by_cases cp : ∀ a,0<c r a
    · obtain ⟨i,ri⟩ : ∃ i,r=Fin.castAdd f i := by
        revert rz
        refine Fin.addCases (motive:=fun i=>g i=0→∃ j,i=Fin.castAdd f j) (fun i _=>⟨i,rfl⟩) ?_ r
        intro i h
        have H : (1:R)=0 := by simpa only [g,Fin.addCases_right] using h
        grind only
      subst r
      let ix := omitFamilyIndex i
      have away j : ix j≠i := omitFamilyIndex_not i j
      have ixI : Function.Injective ix := omitFamilyIndex_inj i
      have ort j (ne : j≠Fin.castAdd f i) : x j=(fun _=>0) :=
        vanishes_if_spanning_polar_orthogonal (fun i=>v (D i)) (c j) (x j) (ce j)
          (fun b=>perp j ne b (cp b))
      have xne j : Fin.castAdd f (ix j)≠Fin.castAdd f i :=
        fun h=>away j (Fin.ext (congrArg (fun k : Fin (q+1+f)=>k.val) h))
      have out j : Fin.natAdd (q+1) j≠Fin.castAdd f i := by
        intro h
        have z := congrArg Fin.val h
        have zz := i.isLt
        change (q+1)+j.val=i.val at z
        omega
      have yi j : y j=(fun _=>0) := by simpa only [x,Fin.addCases_right] using ort _ (out j)
      have vi j : (pk (ix j)).val=(fun _=>0) := by simpa only [x,Fin.addCases_left] using ort _ (xne j)
      have wp j : 0<(pk (ix j)).weight := by simpa only [g,Fin.addCases_left] using gp _ (xne j)
      have wz : (pk i).weight=0 := by simpa only [g,Fin.addCases_left] using rz
      obtain ⟨readyI⟩ := ready i wz
      let E := fun p=>v (A (pick p).1 (pick p).2)
      let geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
      have norm B (bg : good B) j : dot (W0 j) (v B)=0 := geo.2.1 _ bg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (iv B bg) j
      have span (z : Fin (n+7)→R) (zw : ∀ j,dot (W0 j) z=0) (za : ∀ j : Fin (a i),dot (v (A i j.succ)) z=0)
          (zd : ∀ j,dot (v (D j)) z=0) (zb : ∀ j k,dot (v (A (ix j) k)) z=0) : z=(fun _=>0) := by
        apply five_pair_two_polar_full_spanSevenResidual W0 E (fun j=>v (D j)) geo.1 EI DI
          (fun j k=>norm _ (ag _ _) j) (fun j k=>norm _ (dg _) j)
          (fun i j=>DE _ _ j) z zw ?_ zd
        intro k
        change dot (v (A (pick k).1 (pick k).2)) z=0
        rcases omitFamilyIndex_covers i (pick k).1 with h|⟨b,h⟩
        · generalize (pick k).2=j
          revert j
          rw [h]
          intro j
          refine Fin.cases ?_ za j
          have L := congrArg (dot z) (lz i)
          rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right] at L
          rw [AwgnFieldProjection.finSum_succ] at L
          have g : (fun k : Fin (a i)=>l i k.succ*dot z (v (A i k.succ)))=(fun _=>0) := by
            funext k
            rw [AwgnFieldProjection.dot_comm z,za,AwgnFieldToolkit.mul_zero]
          rw [g,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at L
          have nz : l i 0≠0 := by have P:=lp i 0;grind only
          have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
          have E := congrArg (fun b:R=>b*(1/l i 0)) L
          rw [AwgnFieldProjection.dot_comm]
          grind only
        · generalize (pick k).2=j
          revert j
          rw [h]
          exact zb b
      obtain ⟨σ,ss,θ,θp,θm,ed⟩ := divergent_centered_simplex_with_guard_family_targets_seven (fun j=>a (ix j))
        W W0 WL Z o good s K H Q S G K0 sp fr (A i) D (ag i) dg (ai i) di (fun b k=>da b i k)
        (fun j=>A (ix j)) (fun j=>ag (ix j)) (fun j=>aa _ _ (away j)) (fun j k b=>Ne.symm (da b (ix j) k))
        (fun j k ne=>aa _ _ (fun e=>ne (ixI e))) v ω dz (fun j=>az (ix j)) (pk i) readyI (fun j=>pk (ix j))
        F fg (fun j=>fa j i) (fun i j=>Ne.symm (df j i)) (fun i j=>fa i (ix j))
        (fun i j=>by simpa only [yi] using yL i j) (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j))
        wz wp (fun j k=>congrFun (vi j) k) (c (Fin.castAdd f i)) cp
        (by simpa only [x,Fin.addCases_left] using ce (Fin.castAdd f i)) (ta i) DI
        (fun j b=>DE i j.succ b) span iw iv
      exact Or.inr (Or.inl ⟨i,σ,ss,θ,θp,θm,ed⟩)
    · have p : ∃ a,c r a=0 := by
        classical
        apply Classical.byContradiction
        intro h
        exact cp (fun a=>by have H:=c0 r a;have L : c r a≠0 := fun e=>h ⟨a,e⟩;grind only)
      exact Or.inr (Or.inr ⟨c,c0,ce,sep,supp,Or.inl ⟨r,rz,p,gp,perp⟩⟩)
  · exact Or.inr (Or.inr ⟨c,c0,ce,sep,supp,Or.inr two⟩)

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
