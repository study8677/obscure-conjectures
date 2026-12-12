import AWGNNestedMixedEntryAssembly
import AWGNEighthExteriorFamilyRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

structure NestedDirectedSharpGauges (s ui uj D : Nat→R) : Prop where
  gauges : ∃ g h η : Nat→R, ∃ lo hi C : R,
    (∀ t,0<g t) ∧ (∀ t,0<h t) ∧ (∀ t,0<η t) ∧
    0<lo ∧ 0≤hi ∧ 0≤C ∧
    (∀ t,lo*η t*g t≤ui t) ∧ (∀ t,uj t≤hi*η t*h t) ∧
    (∀ t,(g t*h t)*D t≤C) ∧ RealConverges (fun t=>s t/g t) 0

structure NestedPairCoarseGauges (s ui uj Ni Nj : Nat→R) : Prop where
  gauges : ∃ la ai aj L P : Nat→R,
    (∀ t,0<la t) ∧ (∀ t,0<ai t) ∧ (∀ t,0<aj t) ∧ (∀ t,0≤L t) ∧
    (∀ t,la t*ai t≤2*ui t) ∧ (∀ t,uj t≤2*(la t*aj t)) ∧
    (∀ t,Ni t≤L t*ai t) ∧ (∀ t,aj t*Nj t≤P t) ∧
    RealConverges (fun t=>s t*s t*L t*P t) 0

set_option maxHeartbeats 3400000 in
theorem nested_five_owned_kernel {d : Nat}
    (s a : Nat→R) (Z : Nat→Fin 5→Fin d→R) (N u θ : Nat→Fin 5→R)
    (K l h : R) (sp : ∀ t,0<s t) (ap : ∀ t,0<a t) (lp : 0<l) (h0 : 0≤h)
    (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i) (n0 : ∀ t i,0≤N t i)
    (lo : ∀ t i,l*a t*u t i≤θ t i) (hi : ∀ t i,θ t i≤h*a t*u t i)
    (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (coA : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (exteriorSiteA i)) (fun t=>u t (exteriorSiteA j))
      (fun t=>N t (exteriorSiteA i)) (fun t=>N t (exteriorSiteA j)))
    (coB : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (exteriorSiteB i)) (fun t=>u t (exteriorSiteB j))
      (fun t=>N t (exteriorSiteB i)) (fun t=>N t (exteriorSiteB j)))
    (sh : ∀ i j,exteriorGroups i≠exteriorGroups j→NestedDirectedSharpGauges s
      (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (Z t i) (Z t j))) :
    ∀ (i j : Fin 5) (E : Nat→R) (H G : R),0≤H→0≤G→
      (∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j) →
      (i≠j→∀ t,realAbs (E t)≤G*(s t*s t)*(K-dot (Z t i) (Z t j))) →
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
  intro i j E H G H0 G0 c e
  have transfer (i j : Fin 5) (L : RealConverges (fun t=>realAbs (E t)*(u t j/s t)/(u t i/s t)) 0) :=
    nested_owned_reference_entry_transfer s (fun t=>u t i) (fun t=>u t j) (fun t=>θ t i) (fun t=>θ t j)
      a E l h sp (fun t=>up t i) (fun t=>up t j) (fun t=>tp t i) (fun t=>tp t j) ap lp h0
      (fun t=>lo t i) (fun t=>hi t j) L
  have coarse (i j : Fin 5) (C : NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j))
      (E0 : ∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j) :
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
    obtain ⟨la,ai,aj,L,P,lp,aip,ajp,L0,lo,hi,nL,nP,room⟩ := C.gauges
    apply transfer
    exact scaled_same_owner_entries_vanish s la ai aj _ _ _ _ L P E H
      sp lp aip ajp (fun t=>up t i) (fun t=>up t j)
      (fun t=>n0 t i) (fun t=>n0 t j) H0 L0 lo hi nL nP E0 room
  by_cases g : exteriorGroups i=exteriorGroups j
  · let P := fun (i j : Fin 5)=>exteriorGroups i=exteriorGroups j→
      (∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j)→
      (i≠j→∀ t,realAbs (E t)≤G*(s t*s t)*(K-dot (Z t i) (Z t j)))→
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0
    suffices S : ∀ i j,P i j from S i j g c e
    refine exterior_sites_cases (fun i=>∀ j,P i j) ?_ ?_ ?_
    · intro i j
      refine exterior_sites_cases (P (exteriorSiteA i)) ?_ ?_ ?_ j
      · intro j _ c _;exact coarse _ _ (coA i j) c
      · intro j g
        have X : (0:Fin 3)=1 := by simpa only [exteriorGroups,exteriorSites_A,exteriorSites_B,exteriorSites_D] using g
        exact False.elim ((by decide : ¬ ((0:Fin 3)=1)) X)
      · intro g
        have X : (0:Fin 3)=2 := by simpa only [exteriorGroups,exteriorSites_A,exteriorSites_B,exteriorSites_D] using g
        exact False.elim ((by decide : ¬ ((0:Fin 3)=2)) X)
    · intro i j
      refine exterior_sites_cases (P (exteriorSiteB i)) ?_ ?_ ?_ j
      · intro j g
        have X : (1:Fin 3)=0 := by simpa only [exteriorGroups,exteriorSites_A,exteriorSites_B,exteriorSites_D] using g
        exact False.elim ((by decide : ¬ ((1:Fin 3)=0)) X)
      · intro j _ c _;exact coarse _ _ (coB i j) c
      · intro g
        have X : (1:Fin 3)=2 := by simpa only [exteriorGroups,exteriorSites_A,exteriorSites_B,exteriorSites_D] using g
        exact False.elim ((by decide : ¬ ((1:Fin 3)=2)) X)
    · intro j
      refine exterior_sites_cases (P exteriorSiteD) ?_ ?_ ?_ j
      · intro j g
        have X : (2:Fin 3)=0 := by simpa only [exteriorGroups,exteriorSites_A,exteriorSites_B,exteriorSites_D] using g
        exact False.elim ((by decide : ¬ ((2:Fin 3)=0)) X)
      · intro j g
        have X : (2:Fin 3)=1 := by simpa only [exteriorGroups,exteriorSites_A,exteriorSites_B,exteriorSites_D] using g
        exact False.elim ((by decide : ¬ ((2:Fin 3)=1)) X)
      · intro _ c _
        exact transfer _ _ (nested_owned_same_singleton_gram s _ _ E H sp
          (fun t=>up t exteriorSiteD) c (shr exteriorSiteD))
  · have ij : i≠j := fun h=>g (congrArg exteriorGroups h)
    obtain ⟨g',h',η,lo',hi',C,gp,hp,ηp,lop,hi0,C0,lo1,hi1,bd,room⟩ := (sh i j g).gauges
    exact nested_owned_sharp_pair_limit s g' h' η (fun t=>u t i) (fun t=>u t j)
      (fun t=>θ t i) (fun t=>θ t j) a E (fun t=>K-dot (Z t i) (Z t j))
      G C lo' hi' l h sp gp hp ηp (fun t=>up t i) (fun t=>up t j)
      (fun t=>tp t i) (fun t=>tp t j) ap G0 C0 lop hi0 lp h0
      lo1 hi1 (fun t=>lo t i) (fun t=>hi t j) (e ij) bd room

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
