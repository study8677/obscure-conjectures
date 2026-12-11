import AWGNEighthPairRegularProperSetup
import AWGNEighthPairRegularOwnedMaskedSecond

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9500000 in
theorem eighth_pair_regular_physical_proper_route {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (WI : CoordinateIndependent W0)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (inj : Function.Injective (pairRegularSites A B))
    (covers : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (w : Nat→CentroidBlock m→R) (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (d : R) (dp : 0<d) (Ad : ∀ j,v (A 1) j= -(d*v (A 0) j))
    (bz : ∀ i,ω (B i)=0) (VI : CoordinateIndependent (fun i=>v (B i)))
    (an : ∀ i,dot (W0 i) (v (A 0))=0) (bn : ∀ i j,dot (W0 i) (v (B j))=0)
    (off : ∀ i j,i≠j→dot (v (B i)) (v (B j))≤0)
    (abor : ∀ i,dot (v (A 0)) (v (B i))=0)
    (f : Fin (k+1)→Fin (n+4)→R)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0)
    (afor : ∀ i,dot (v (A 0)) (f i)=0)
    (r : Nat) (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (α : Nat→Fin 2→R) (αp : ∀ t i,0<α t i) (α1 : ∀ t,finSum (α t)=1)
    (LA : Nat→R) (LA0 : ∀ t,0≤LA t) (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (probe : Nat→Fin (n+4)→R) (probeL : ∀ j,RealConverges (fun t=>probe t j) (v (A 0) j))
    (x : Fin (n+4)→R) (xW : ∀ i,dot (W0 i) x=0) (xP : 0<dot x x)
    (c : Fin 3→R) (c0 : ∀ i,0≤c i) (cz : ∃ i,c i=0)
    (ant : x=(fun j=> -(coordinates (fun i=>v (B i)) c j)))
    (sep : ∀ i j,c i=0→0<c j→dot (v (B i)) (v (B j))=0)
    (pol : ∀ i,0<c i→∀ j,dot (v (B i)) (f j)=0) :
    let hw := fr.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let q₀ := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    (∀ t,dot (probe t) (P t)=0) →
    (∀ j,RealConverges (fun t=>q₀ t*P t j) (x j)) →
    RealConverges q₀ 0 →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i))) (fun t=>dot (P t) (Z t (B i))) K) →
    ∃ l b : Nat,l+b=3 ∧ 0<l ∧ 0<b ∧
    ∃ Active : Fin l→Fin 3,∃ Unused : Fin b→Fin 3,
      Function.Injective Active ∧ Function.Injective Unused ∧
      (∀ i j,Active i≠Unused j) ∧ (∀ i,(∃ j,i=Active j) ∨ ∃ j,i=Unused j) ∧
      (∀ i,0<c (Active i)) ∧ x=(fun j=> -(coordinates (fun i=>v (B (Active i))) (fun i=>c (Active i)) j)) ∧
      let E := Fin.cases (motive:=fun _ : Fin (l+1)=>Fin (n+4)→R) (fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))) (fun i=>v (B (Active i)))
      CoordinateIndependent E ∧ (∀ i j,dot (W0 i) (E j)=0) ∧
      (∀ i j,dot (E i) (v (B (Unused j)))=0) ∧ (∀ i j,dot (E i) (f j)=0) ∧
    ∃ J : Nat,∃ α' : Nat→Fin 2→R,∃ β βhat : Nat→Fin 3→R,∃ D : Fin 3→R,
      (∀ t i,0<α' t i ∧ α (t+J) i≤2*α' t i ∧ α' t i≤2*α (t+J) i) ∧
      (∀ t i,0≤β t i ∧ β t i≤βhat t i ∧ 0<βhat t i) ∧
      (∀ t i,(∀ j,Active j≠i)→β t i=0) ∧ (∀ t i,βhat t (Active i)=β t (Active i)) ∧
      (∀ i,0<D i) ∧ (∀ i,RealConverges (fun t=>q₀ (t+J)*βhat t i/z (t+J) i) (D i)) ∧
      let raw := fun t=>pairRegularSites (α' t) (β t)
      let N := fun t=>finSum (raw t)
      let η := fun t i=>raw t i/N t
      let M := fun t=>coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (η t)
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (M t)
      let g := fun t=>q₀ (t+J)*N t
      (∀ t i,0≤η t i) ∧ (∀ t,finSum (η t)=1) ∧
      (∀ t i,dot (E i) (P t)=0) ∧
      (∀ j,RealConverges (fun t=>g t*P t j) 0) ∧
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (motive:=fun _ : Fin (k+2)=>Fin (n+4)→R) (M (σ t)) (fun i=>Z (σ t+J) (F i))) ∨
      ∃ q : Nat→R,∃ y : Fin (n+4)→R,∃ c : Fin b→R,
        (∀ t,0<q t) ∧ RealConverges q 0 ∧ (∀ i,0≤c i) ∧ 0<dot y y ∧
        y=(fun j=> -(coordinates (fun i=>v (B (Unused i))) c j)) ∧
        (∀ i j,c i=0→0<c j→dot (v (B (Unused i))) (v (B (Unused j)))=0) ∧
        (∀ i,0<c i→∀ j,dot (v (B (Unused i))) (f j)=0) ∧
        (∀ j,RealConverges (fun t=>q t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>g (σ t)/q t) 0 ∧
        ∀ i,RealConverges (fun t=>q t*z (σ t+J) (Unused i)*(K-dot (M (σ t)) (Z (σ t+J) (B (Unused i))))) (-(dot y (v (B (Unused i)))))) := by
  intro hw U P q₀ z pO xL qL rel
  obtain ⟨PA,zL,vL,l,b,sizes,lp,bp,Active,Unused,Si,Ti,dis,part,cp,rep,Ei,EW,ve,fe⟩ :=
    eighth_pair_regular_proper_support_setup W W0 WL Z o good A B ag bg v ω s K H Q S G fr w w0 wl vl mass
      az d dp Ad bz VI an bn abor f afor r p hp α αp α1 probe probeL x xW xP c c0 cz ant sep pol pO xL
  let E := Fin.cases (motive:=fun _ : Fin (l+1)=>Fin (n+4)→R) (fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))) (fun i=>v (B (Active i)))
  refine ⟨l,b,sizes,lp,bp,Active,Unused,Si,Ti,dis,part,cp,rep,Ei,EW,ve,fe,?_⟩
  exact eighth_pair_regular_owned_masked_second sizes W W0 WL WI E Ei EW Z o good A B F ag bg fg
    inj fa fb Active Unused Si Ti part dis s q₀ LA K H Q S G fr sp sL qL (fun _=>compact_weight_positive _ _)
    α α1 LA0 major shr (fun i=>v (B i)) VI bn ve off f fl (fun i j=>fn j i) fe covers
    (v (A 0)) x (fun i=>c (Active i)) cp rep (fun _=>rfl) (fun _=>rfl) P PA xL rel zL vL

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
