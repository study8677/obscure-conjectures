import AWGNPreparedCompactSponsorNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13500000 in
theorem retuned_prepared_head_zero_from_exterior_sponsor {m n d a e b : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (α : Nat→Fin a→R) (αp : ∀ t i,0<α t i) (αm : ∀ t,finSum (α t)=1)
    (r : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*α t j/α t i) 0)
    (E : Fin e→Fin d→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t)
      (coordinates (fun j=>Z t (A j)) (α t)))=0)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (da : ∀ i,D≠A i)
    (sponsor : HistoricalGuardSponsor W Z o good s K S (v D)) (dis : ∀ i j,sponsor.atoms i≠A j)
    (B : Fin b→CentroidBlock m) (bg : ∀ i,good (B i)) (bz : ∀ i,ω (B i)=0) (ba : ∀ i j,B i≠A j)
    (l : Fin b→R) (lp : ∀ i,0<l i) (lz : coordinates (fun j=>v (B j)) l=(fun _=>0))
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      dot (v D) x=0→(∀ j,dot (v (B j)) x=0)→x=(fun _=>0)) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
    ∃ P : PreparedBlockCrossBudget (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S A (fun t=>α (σ t)),
      ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (σ t) (P.p i)) (P.hp t)
        (coordinates (fun i=>Z (σ t) (A i)) (α (σ t))) j) 0 := by
  obtain ⟨_,o',loc,po,oi,co,_,hp⟩ := selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,_xG,m,xW,xE,pol,P,eq⟩ := compact_prepared_merge_without_opponent W W0 WL
    Z o good s K H Q S G sp fr A ag (fun _ _ e=>ai e) o' loc oi po co hp α αp αm r E v ω probe iw iv
  let U := fun t=>coordinates (fun i=>Z (σ t) (A i)) (α (σ t))
  let y := fun t=>orthogonalResidual (fun i=>W (σ t) (P.p i)) (P.hp t) (U t)
  let y' := fun t=>orthogonalResidual (fun i=>W (σ t) (o' i)) (hp (σ t)) (U t)
  have Y : y=y' := funext eq
  have g : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>y t) 0) Ω := by rw [Y];exact wL
  have z j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>y t) 0*y t j) (x j) := by rw [Y];exact xL j
  have xp := P.compact_no_return_from_sponsor (fun t=>sp (σ t)) (v D) (sponsor.along σ ss) dis Ω x (pol D dg da dz) g z
  have xb := positive_dependency_polar_is_orthogonal (fun i=>v (B i)) l lp lz x (fun i=>pol _ (bg i) (ba i) (bz i))
  have xz := span x xW xE xp xb
  have zero : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
  rw [xz,zero,AwgnFieldToolkit.add_zero] at m
  refine ⟨σ,ss,P,fun a=>?_⟩
  have wp : 0<Ω := by rw [m];grind only
  have r := recovery_limit_when_weight_positive _ _ _ _ wp g (z a)
  have eq : x a/Ω=0 := by rw [congrFun xz a,m];grind only
  rwa [eq] at r

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
