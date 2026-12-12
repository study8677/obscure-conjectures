import AWGNTwoPolarSupportsFiveSixResidual
import AWGNSimplexFamilyTwoPolarNormalSpaceFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8500000 in
theorem full_tail_rank_two_guard_routes_six {m n f k : Nat} (a : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin k)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v) (fa : ∀ i j u,F i≠A j u)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin k)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 4→Sigma (fun i : Fin k=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (D : Fin 2→CentroidBlock m) (dg : ∀ a,good (D a)) (dz : ∀ a,ω (D a)=0)
    (DI : CoordinateIndependent (fun a=>v (D a))) (dp : ∀ a,0<dot (v (D a)) (v (D a)))
    (off : ∀ a b,a≠b→dot (v (D a)) (v (D b))≤0)
    (da : ∀ a i j,D a≠A i j) (df : ∀ a i,D a≠F i)
    (DE : ∀ i a,dot (v (A (pick i).1 (pick i).2)) (v (D a))=0)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
    let M := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i))
    let x : Fin (k+f)→Fin (n+6)→R := Fin.addCases (fun i=>(pk i).val) y
    let g : Fin (k+f)→R := Fin.addCases (fun i=>(pk i).weight) (fun _ : Fin f=>(1:R))
    ∃ b : Fin (k+f)→Fin 2→R,
      (∀ i a,0≤b i a) ∧ (∀ i,x i=(fun j=> -(coordinates (fun a=>v (D a)) (b i) j))) ∧
      (∀ i a a',b i a=0→0<b i a'→dot (v (D a)) (v (D a'))=0) ∧
      (∀ i,g i=0→∃ a,0<b i a) ∧
      ((HasTargetDotEdges (k+f) M) ∨
       ((∃ r,g r=0 ∧ (∀ j,j≠r→0<g j) ∧ (∀ j,j≠r→∀ a,0<b r a→dot (v (D a)) (x j)=0)) ∨
        ∃ r r',r≠r' ∧ g r=0 ∧ g r'=0 ∧ dot (v (D 0)) (v (D 1))=0 ∧
          (∀ a,0<b r a→b r' a=0) ∧ (∀ i,i≠r→i≠r'→0<g i ∧ x i=(fun _=>0)))) := by
  classical
  intro inv wl vl U M x g
  let q := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
  let P : Nat→Fin (k+f)→Fin (n+6)→R := fun t=>Fin.addCases (q t) (fun i=>Z (τ t) (F i))
  let u : Nat→Fin (k+f)→R := fun t=>Fin.addCases (fun i=>compactSiteWeight (fun _ : Fin 1=>q t i) 0) (fun _ : Fin f=>(1:R))
  have rels := simplex_family_in_two_polar_normal_space_fiveSixResidual (fun i=>a i+1) W W0 WL Z o good A ag aa F fg fi fa
    s K H Q S G fr ω v az l lp lz pick EI D dg dz DI off da df DE τ ts pk y yL wl vl
  obtain ⟨family,polar,rel⟩ := rels
  let b := fun i=>Classical.choose (family i)
  have bs i := Classical.choose_spec (family i)
  have up t i : 0<u t i := Fin.addCases (motive:=fun i=>0<u t i)
    (fun a=>by simpa only [u,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>q t a) 0)
    (fun _=>by simp only [u,Fin.addCases_right];grind only) i
  have g0 i : 0≤g i := Fin.addCases (motive:=fun i=>0≤g i)
    (fun a=>by simpa only [g,Fin.addCases_left] using (pk a).weight0)
    (fun _=>by simp only [g,Fin.addCases_right];grind only) i
  have gL i : RealConverges (fun t=>u t i) (g i) := Fin.addCases (motive:=fun i=>RealConverges (fun t=>u t i) (g i))
    (fun a=>by simpa only [u,g,Fin.addCases_left] using (pk a).weightL)
    (fun _=>by simp only [u,g,Fin.addCases_right];exact limit_const 1) i
  have pL i j : RealConverges (fun t=>u t i*P t i j) (x i j) := Fin.addCases
    (motive:=fun i=>RealConverges (fun t=>u t i*P t i j) (x i j))
    (fun i=>by simpa only [u,P,x,Fin.addCases_left] using (pk i).valL j)
    (fun i=>by simpa only [u,P,x,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using
      limit_along_strict_steps _ _ (yL i j) τ ts) i
  refine ⟨b,fun i=>(bs i).1,fun i=>(bs i).2.1,fun i=>(bs i).2.2.1,fun i=>(bs i).2.2.2,?_⟩
  rcases compact_two_polar_family_routesSixResidual M P K u g x (fun a=>v (D a)) DI dp b
    (fun i=>(bs i).1) (fun i=>(bs i).2.1) (fun i=>(bs i).2.2.1) (fun i=>(bs i).2.2.2)
    polar up g0 gL pL rel with ⟨_,ed⟩|other
  · left
    let L := List.finRange (k+f)
    let pairs := withinList L
    have ne e (em : e∈pairs) : e.1≠e.2 := (within_pair_mem L e em).2.2 (List.nodup_finRange _)
    let r : Fin (k+f)×Fin (k+f)→R := fun e=>if h : e.1≠e.2 then Classical.choose (ed _ _ h) else 0
    have lim e (em : e∈pairs) : RealConverges (fun t=>dot (M t e.1) (M t e.2)) (r e) := by
      simpa only [r,dite_eq_left (ne e em)] using (Classical.choose_spec (ed _ _ (ne e em))).2
    have nonneg : 0≤realListSum pairs r := PlanarAux.planar_fold_nonneg pairs _ (fun e em=>by
      simpa only [r,dite_eq_left (ne e em)] using (Classical.choose_spec (ed _ _ (ne e em))).1)
    have count : (k+f)*(k+f-1)≤2*pairs.length := by
      have E := within_list_count L
      have H : L.length=k+f := by simp [L]
      rw [H] at E
      change (k+f)*(k+f-1)≤2*(withinList L).length
      simpa only [Nat.mul_sub,Nat.mul_one] using (show (k+f)*(k+f)-(k+f)≤2*(withinList L).length by omega)
    exact ⟨pairs,count,within_oriented_unique L (List.nodup_finRange _),ne,r,lim,nonneg⟩
  · exact Or.inr other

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
