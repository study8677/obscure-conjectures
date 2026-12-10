import AWGNEighthPairSingletonInitialRoutes
import AWGNEighthActualExteriorCoveringAfterDualClose

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def PairSingletonRawRoute {m d k : Nat} (Z : Nat→CentroidBlock m→Fin d→R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (f : Fin k→Fin d→R) : Prop :=
  ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ Θ β : Nat→Fin 2→R,∃ μ : Nat→R,
    (∀ t i,0≤Θ t i) ∧ (∀ t i,0≤β t i) ∧ (∀ t,0≤μ t) ∧
    (∀ t,finSum (Θ t)+μ t=1) ∧ (∀ t,finSum (β t)=1) ∧
    let U := fun t j=>coordinates (fun i=>Z (σ t) (A i)) (Θ t) j+μ t*Z (σ t) D j
    let V := fun t=>coordinates (fun i=>Z (σ t) (B i)) (β t)
    let G := fun t i=>Z (σ t) (F i)
    ((HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (G t))) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (G t)) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (G t))) ∨
      (∀ i j,f i j=0))

theorem exterior_swap_sites_inverse {m : Nat} (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) :
    ∃ σ : Fin 5→Fin 5, Function.Injective σ ∧ (∀ i,exteriorSites B A D i=exteriorSites A B D (σ i)) ∧
      ∀ i,∃ j,σ j=i := by
  let σ := exteriorSites exteriorSiteB exteriorSiteA exteriorSiteD
  have σA i : σ (exteriorSiteA i)=exteriorSiteB i := exteriorSites_A _ _ _ i
  have σB i : σ (exteriorSiteB i)=exteriorSiteA i := exteriorSites_B _ _ _ i
  have σD : σ exteriorSiteD=exteriorSiteD := exteriorSites_D _ _ _
  have sq i : σ (σ i)=i := by
    refine exterior_sites_cases (fun i=>σ (σ i)=i) ?_ ?_ ?_ i
    · intro j;rw [σA,σB]
    · intro j;rw [σB,σA]
    · rw [σD,σD]
  refine ⟨σ,fun i j h=>by have H:=congrArg σ h;rwa [sq,sq] at H,?_,fun i=>⟨σ i,sq i⟩⟩
  exact exterior_sites_cases _
    (fun i=>by rw [σA,exteriorSites_A,exteriorSites_B])
    (fun i=>by rw [σB,exteriorSites_B,exteriorSites_A])
    (by rw [σD,exteriorSites_D,exteriorSites_D])

set_option maxHeartbeats 6800000 in
theorem eighth_covering_postdual_has_oriented_singleton_route {m n k : Nat}
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (v : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K : R) (K0 : 0≤K)
    (h : EighthActualExteriorCoveringPostDualPacket Z good A B D v f o s K)
    (inj : Function.Injective (exteriorSites A B D)) (gl : ∀ i,good (exteriorSites A B D i))
    (fd : ∀ i j,F i≠exteriorSites A B D j) (fg : ∀ i,good (F i))
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (Aro Bro : R) (Arop : 0<Aro) (Brop : 0<Bro)
    (Av : ∀ j,v (A 1) j= -(Aro*v (A 0) j)) (Bv : ∀ j,v (B 1) j= -(Bro*v (B 0) j))
    (AB : dot (v (A 0)) (v (B 0))=0) (dv : 0<dot (v D) (v D)) :
    PairSingletonRawRoute Z A B D F f ∨ PairSingletonRawRoute Z B A D F f := by
  obtain ⟨W,W0,H,Q,S,G,fr,α,β,w,u,p,q,L,M,WL,α0,β0,α1,β1,wp,up,wL,uL,pn,qn,dn,PA0,PB0,
    rates,proj,pPos,qPos,fn,fAB,sp,sL,finite,heavy,routeShape⟩ := h
  let hw := fr.2.2.2.2.2.2.2.1
  obtain ⟨PA,QB,pA,pB,pq⟩ := proj
  obtain ⟨swap,swapI,swapE,swapS⟩ := exterior_swap_sites_inverse A B D
  have inj' : Function.Injective (exteriorSites B A D) := fun {i j} h=>swapI (inj ((swapE i).symm.trans (h.trans (swapE j))))
  have gl' i : good (exteriorSites B A D i) := (swapE i).symm ▸ gl (swap i)
  have fd' i j : F i≠exteriorSites B A D j := by rw [swapE];exact fd i (swap j)
  have finite' (E : CentroidBlock m) (eg : good E) (h : ∀ i,E≠exteriorSites B A D i) : ∃ y : Fin (n+4)→R,∀ j,RealConverges (fun t=>Z t E j) (y j) := by
    apply finite E eg
    intro i ei
    obtain ⟨j,rfl⟩ := swapS i
    exact h j (ei.trans (swapE j).symm)
  have hD := heavy D (by simpa only [exteriorSites_D] using gl exteriorSiteD) ⟨exteriorSiteD,(exteriorSites_D A B D).symm⟩
  have hA i := heavy (A i) (by simpa only [exteriorSites_A] using gl (exteriorSiteA i)) ⟨exteriorSiteA i,(exteriorSites_A A B D i).symm⟩
  have hB i := heavy (B i) (by simpa only [exteriorSites_B] using gl (exteriorSiteB i)) ⟨exteriorSiteB i,(exteriorSites_B A B D i).symm⟩
  have AB' : dot (v (B 0)) (v (A 0))=0 := (dot_comm _ _).trans AB
  have qp' : RelativeScoreTail (fun t=>dot (coordinates (fun i=>Z t (B i)) (β t))
      (coordinates (fun i=>Z t (A i)) (α t))) (fun t=>dot (QB t) (PA t)) K := by
    simpa only [dot_comm] using pq
  have oD := rates.orthLimits (v D) (Or.inr (Or.inr rfl))
  have op := rates.orthLimits p (Or.inl rfl)
  have oq := rates.orthLimits q (Or.inr (Or.inl rfl))
  have Acl (Az : L=0) (ant : ∃ x y:R,0<x ∧ 0<y ∧ ∀ j,x*p j+y*v D j=0) :
      PairSingletonRawRoute Z A B D F f := by
    have AW : RealConverges w 0 := by rw [←Az];exact wL
    have packet : ExteriorPairCoveringProjectedPacket W Z o good A α s w K 0 p PA := by rw [←Az];exact pA
    obtain ⟨σ,σs,Θ,μ,t0,m0,tm,route⟩ := eighth_fixed_antipodal_pair_singleton_from_initial_frame W W0 WL rates.orthRows
      Z o good s K H Q S G K0 fr A B D F α β w u M (v (A 0)) (v (B 0)) (v D) p q (fun i=>v (B i))
      f PA QB packet pB pq sp sL wp up AW uL α1 β1 rates.shrinkA Bro Brop rfl Bv
      rates.orthOwned.1 rates.orthOwned.2 dn rates.ownedNonzero.1 rates.ownedNonzero.2 dv AB oD.1 oD.2
      qn oq.1 oq.2 fn (fun i=>(fAB i).1) (fun i=>(fAB i).2) qPos fg fl ant inj gl fd finite
      (fun i=>Fin.cases hD.1 (fun j=>(hB j).1) i) hD.2 (fun i=>(hB i).2) (PA0 Az) PB0
    refine ⟨σ,σs,Θ,fun t=>β (σ t),μ,t0,fun t i=>β0 _ _,m0,tm,fun t=>β1 _,?_⟩
    rcases route with r|r
    · exact Or.inl r
    · exact Or.inr r.2
  have Bcl (Bz : M=0) (ant : ∃ x y:R,0<x ∧ 0<y ∧ ∀ j,x*q j+y*v D j=0) :
      PairSingletonRawRoute Z B A D F f := by
    have BW : RealConverges u 0 := by rw [←Bz];exact uL
    have packet : ExteriorPairCoveringProjectedPacket W Z o good B β s u K 0 q QB := by rw [←Bz];exact pB
    obtain ⟨σ,σs,Θ,μ,t0,m0,tm,route⟩ := eighth_fixed_antipodal_pair_singleton_from_initial_frame W W0 WL rates.orthRows
      Z o good s K H Q S G K0 fr B A D F β α u w L (v (B 0)) (v (A 0)) (v D) q p (fun i=>v (A i))
      f QB PA packet pA qp' sp sL up wp BW wL β1 α1 rates.shrinkB Aro Arop rfl Av
      rates.orthOwned.2 rates.orthOwned.1 dn rates.ownedNonzero.2 rates.ownedNonzero.1 dv AB' oD.2 oD.1
      pn op.2 op.1 fn (fun i=>(fAB i).2) (fun i=>(fAB i).1) pPos fg fl ant inj' gl' fd' finite'
      (fun i=>Fin.cases hD.1 (fun j=>(hA j).1) i) hD.2 (fun i=>(hA i).2) (PB0 Bz) PA0
    refine ⟨σ,σs,Θ,fun t=>α (σ t),μ,t0,fun t i=>α0 _ _,m0,tm,fun t=>α1 _,?_⟩
    rcases route with r|r
    · exact Or.inl r
    · exact Or.inr r.2
  rcases routeShape with h|h|⟨Az,Bz,h⟩
  · exact Or.inr (Bcl h.2.1 h.2.2.2.1)
  · exact Or.inl (Acl h.1 h.2.2.2.1)
  · rcases h with h|h
    · exact Or.inl (Acl Az h)
    · exact Or.inr (Bcl Bz h)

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
