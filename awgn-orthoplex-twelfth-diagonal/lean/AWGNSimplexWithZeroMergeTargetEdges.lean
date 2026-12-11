import AWGNThreePairMergeEntryRates
import AWGNSimplexCoveringCompact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem simplex_with_zero_merge_target_edges {m n f a b e : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+4)→R) (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bd : ∀ i j,B i≠A j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R) (bz : ∀ i,ω (B i)=0)
    (l : Fin (b+1)→R) (lp : ∀ i,0<l i) (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (span : ∀ x : Fin (n+4)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→(∀ i,dot (v (B i)) x=0)→x=(fun _=>0))
    (pc : SimplexCompactCovering W W0 Z o good B s K S v id)
    (Bzero : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W t (pc.p i)) (pc.h t)
        (coordinates (fun i=>Z t (B i)) (pc.α t)) j) 0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (Fzero : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (pc.α t)
    let hw := fr.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ,StrictSteps σ ∧ HasTargetDotEdges (f+2)
      (fun t=>Fin.cases (U (σ t)) (Fin.cases (V (σ t)) (fun i=>Z (σ t) (F i)))) := by
  intro U V hw inv probe invL vL
  obtain ⟨r,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W hw o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,P0,a,b,a0,b0,aL,bL,err,axis⟩ :=
    positive_dependency_closes_fixed_probe_merge (fun _ : Fin 1=>b) W W0 WL Z o good s K H Q S G sp fr A ag
      (fun i j e=>ai e) p loc pi po co hp γ γp γm rate E (fun _ : Fin 1=>B) (fun _=>bg) (fun _=>bd) v ω (fun _=>bz)
      (fun _=>l) (fun _=>lp) (fun _=>lz) (fun x h he f=>span x h he (f 0)) probe invL vL
  let L := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h σ ss
  let P := fun t=>orthogonalResidual (fun i=>W (σ t) (p i)) (hp (σ t)) (U (σ t))
  let Qr := fun t=>orthogonalResidual (fun i=>W (σ t) (pc.p i)) (pc.h (σ t)) (V (σ t))
  have bp t : 0<s (σ t) := sp _
  have e0 t : 0≤b t/s (σ t) := frame_div_nonnegative _ _ (b0 t) (bp t)
  have be t : s (σ t)*(b t/s (σ t))=b t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show s (σ t)≠0 by have X:=bp t;grind only)
    grind only
  have UV : RelativeScoreTail (fun t=>dot (U (σ t)) (V (σ t))) (fun t=>dot (P t) (Qr t)) K := by
    let Y := fun t i=>Z (σ t) (B i)
    let T := fun t i=>W (σ t) (pc.p i)
    let coeff := fun t=>projectionCoefficients (T t) (pc.h (σ t)) (V (σ t))
    apply two_owner_external_cross_tail (fun t=>U (σ t)) P Y (fun t=>pc.α (σ t)) (fun t i=>le_of_lt (pc.ap _ i))
      (fun t=>pc.am _) T coeff pc.loc K S a (fun t=>s (σ t)) (fun t=>b t/s (σ t))
      (fun t=>pc.coef (σ t)) a0 (fun t=>le_of_lt (sp _)) e0 (fun t=>pc.coef0 _) aL bL (L _ _ pc.coefL)
      (fun t i=>(err t _ (bg i) (bd i)).1) (fun t i=>(err t _ (bg i) (bd i)).2) ?_ (fun t i=>pc.budget (σ t) i)
    intro t i
    rw [be,dot_comm (P t)]
    have Ho := axis t (pc.p i) (fun j=>by rw [pc.po];exact bd _ j)
    rwa [pc.po] at Ho
  have B0 j : RealConverges (fun t=>Qr t j) 0 := L _ _ (Bzero j)
  have dot0 {X Y : Nat→Fin (n+4)→R} (x : ∀ j,RealConverges (fun t=>X t j) 0) (y : ∀ j,RealConverges (fun t=>Y t j) 0) :
      RealConverges (fun t=>dot (X t) (Y t)) 0 := by
    have h := limit_dot _ _ _ _ x y
    simpa only [AwgnFieldProjection.dot_zero_right] using h
  have uv := relative_score_tail_limit UV (dot0 P0 B0)
  have uf i : RealConverges (fun t=>dot (U (σ t)) (Z (σ t) (F i))) 0 := by
    have Rl : RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) (F i)))
        (fun t=>dot (P t) (Z (σ t) (F i))) K :=
      ⟨fun t=>(err t _ (fg i) (fd i)).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,
        aL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ (fg i) (fd i)).2⟩
    exact relative_score_tail_limit Rl (dot0 P0 (fun j=>L _ _ (Fzero i j)))
  have vf i : RealConverges (fun t=>dot (V (σ t)) (Z (σ t) (F i))) 0 := by
    have H := relative_score_tail_limit (covering_simplex_external_relative pc (F i) (fg i) (fb i)) (dot0 Bzero (Fzero i))
    exact L _ _ H
  let M : Nat→Fin (f+2)→Fin (n+4)→R := fun t=>Fin.cases (U (σ t)) (Fin.cases (V (σ t)) (fun i=>Z (σ t) (F i)))
  have all i j (ne : i≠j) : RealConverges (fun t=>dot (M t i) (M t j)) 0 := by
    revert ne
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases (fun h=>False.elim (h rfl)) (fun a _=>?_) j
      exact Fin.cases uv uf a
    · refine Fin.cases (fun _=>?_) (fun b=>?_) j
      · rw [show (fun t=>dot (M t a.succ) (M t 0))=(fun t=>dot (M t 0) (M t a.succ)) from funext (fun t=>dot_comm _ _)]
        exact Fin.cases uv uf a
      · refine Fin.cases (fun h=>?_) (fun a h=>?_) a
        · revert h
          refine Fin.cases (fun h=>False.elim (h rfl)) (fun i _=>vf i) b
        · revert h
          refine Fin.cases (fun _=>?_) (fun i _=>?_) b
          · change RealConverges (fun t=>dot (Z (σ t) (F a)) (V (σ t))) 0
            simpa only [dot_comm (Z _ _) (V _)] using vf a
          · exact dot0 (fun j=>L _ _ (Fzero a j)) (fun j=>L _ _ (Fzero i j))
  have H := target_dot_edges_of_compression M (fun _ : Fin (f+2)=>fun i : Fin 0=>Fin.elim0 i)
    (fun _=>0) (fun i j h=>all i j h) (fun i j _=>by unfold dot;rw [AwgnFieldProjection.finSum_zero_size];exact AwgnFieldToolkit.le_refl)
  exact ⟨σ,ss,by simpa only [Nat.sub_zero] using H⟩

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
