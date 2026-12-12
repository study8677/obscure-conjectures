import AWGNPairCoveringOverlapScoresUniversalResidual
import AWGNThreePairMergeEntryRates
import AWGNThreePairsCompactLine
import AWGNPositiveDependencyClosesProbedMerge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem antipodal_family_with_zero_merge_target_edges_universalResidual {m n f k a e zdim : Nat}
    (W : Nat→Fin n→Fin (n+zdim)→R) (W0 : Fin n→Fin (n+zdim)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+zdim)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+zdim)→R) (B : Fin k→Fin 2→CentroidBlock m)
    (bg : ∀ i j,good (B i j)) (bd : ∀ i j a,B i j≠A a)
    (bdis : ∀ i j,i≠j→∀ u v,B i u≠B j v)
    (v : CentroidBlock m→Fin (n+zdim)→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (l : Fin k→Fin 2→R) (lp : ∀ i j,0<l i j) (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (span : ∀ x : Fin (n+zdim)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→x=(fun _=>0))
    (pc : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o good (B i) s K S v id)
    (Bzero : ∀ i j,RealConverges (fun t=>orthogonalResidual (fun j=>W t ((pc i).p j)) ((pc i).h t)
        (coordinates (fun j=>Z t (B i j)) ((pc i).α t)) j) 0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠A j) (fb : ∀ i j l,F i≠B j l)
    (Fzero : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let V := fun t i=>coordinates (fun j=>Z t (B i j)) ((pc i).α t)
    let hw := fr.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ,StrictSteps σ ∧ HasTargetDotEdges ((k+f)+1)
      (fun t=>Fin.cases (U (σ t)) (Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i)))) := by
  intro U V hw inv probe invL vL
  obtain ⟨r,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W hw o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,P0,a,b,a0,b0,aL,bL,err,axis⟩ :=
    positive_dependency_closes_fixed_probe_merge (fun _ : Fin k=>1) W W0 WL Z o good s K H Q S G sp fr A ag
      (fun i j e=>ai e) p loc pi po co hp γ γp γm rate E B bg bd v ω bz l lp lz span probe invL vL
  let L := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h σ ss
  let P := fun t=>orthogonalResidual (fun i=>W (σ t) (p i)) (hp (σ t)) (U (σ t))
  let Qr := fun t k=>orthogonalResidual (fun i=>W (σ t) ((pc k).p i)) ((pc k).h (σ t)) (V (σ t) k)
  have bp t : 0<s (σ t) := sp _
  have e0 t : 0≤b t/s (σ t) := frame_div_nonnegative _ _ (b0 t) (bp t)
  have be t : s (σ t)*(b t/s (σ t))=b t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show s (σ t)≠0 by have X:=bp t;grind only)
    grind only
  have UV k : RelativeScoreTail (fun t=>dot (U (σ t)) (V (σ t) k)) (fun t=>dot (P t) (Qr t k)) K := by
    let Y := fun t i=>Z (σ t) (B k i)
    let T := fun t i=>W (σ t) ((pc k).p i)
    let coeff := fun t=>projectionCoefficients (T t) ((pc k).h (σ t)) (V (σ t) k)
    apply two_owner_external_cross_tail (fun t=>U (σ t)) P Y (fun t=>(pc k).α (σ t)) (fun t i=>le_of_lt ((pc k).ap _ i))
      (fun t=>(pc k).am _) T coeff (pc k).loc K S a (fun t=>s (σ t)) (fun t=>b t/s (σ t))
      (fun t=>(pc k).coef (σ t)) a0 (fun t=>le_of_lt (sp _)) e0 (fun t=>(pc k).coef0 _) aL bL (L _ _ (pc k).coefL)
      (fun t i=>(err t _ (bg k i) (bd k i)).1) (fun t i=>(err t _ (bg k i) (bd k i)).2) ?_ (fun t i=>(pc k).budget (σ t) i)
    intro t i
    rw [be,dot_comm (P t)]
    have Ho := axis t ((pc k).p i) (fun j=>by rw [(pc k).po];exact bd k _ j)
    rwa [(pc k).po] at Ho
  have B0 k j : RealConverges (fun t=>Qr t k j) 0 := L _ _ (Bzero k j)
  have dot0 {X Y : Nat→Fin (n+zdim)→R} (x : ∀ j,RealConverges (fun t=>X t j) 0) (y : ∀ j,RealConverges (fun t=>Y t j) 0) :
      RealConverges (fun t=>dot (X t) (Y t)) 0 := by
    have h := limit_dot _ _ _ _ x y
    simpa only [AwgnFieldProjection.dot_zero_right] using h
  have uv k := relative_score_tail_limit (UV k) (dot0 P0 (B0 k))
  have uf i : RealConverges (fun t=>dot (U (σ t)) (Z (σ t) (F i))) 0 := by
    have Rl : RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) (F i)))
        (fun t=>dot (P t) (Z (σ t) (F i))) K :=
      ⟨fun t=>(err t _ (fg i) (fd i)).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,
        aL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ (fg i) (fd i)).2⟩
    exact relative_score_tail_limit Rl (dot0 P0 (fun j=>L _ _ (Fzero i j)))
  have vf k i : RealConverges (fun t=>dot (V (σ t) k) (Z (σ t) (F i))) 0 := by
    have H := relative_score_tail_limit (covering_pair_external_relative_universalResidual (pc k) (F i) (fg i) (fb i k))
      (dot0 (Bzero k) (Fzero i))
    exact L _ _ H
  have vv i j (ne : i≠j) : RealConverges (fun t=>dot (V (σ t) i) (V (σ t) j)) 0 := by
    have H := relative_score_tail_limit
      (covering_pair_relative_cross_universalResidual (pc i) (pc j) (bg j) (bdis j i (Ne.symm ne)) (fun t=>le_of_lt (sp t)))
      (dot0 (Bzero i) (Bzero j))
    exact L _ _ H
  let Tail : Nat→Fin (k+f)→Fin (n+zdim)→R := fun t=>Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i))
  have mixed i : RealConverges (fun t=>dot (U (σ t)) (Tail t i)) 0 :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>dot (U (σ t)) (Tail t i)) 0)
      (fun a=>by simpa only [Tail,Fin.addCases_left] using uv a)
      (fun b=>by simpa only [Tail,Fin.addCases_right] using uf b) i
  have cross i j (ne : i≠j) : RealConverges (fun t=>dot (Tail t i) (Tail t j)) 0 := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RealConverges (fun t=>dot (Tail t i) (Tail t j)) 0) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RealConverges (fun t=>dot (Tail t (Fin.castAdd f a)) (Tail t j)) 0) ?_ ?_ j
      · intro b h
        simpa only [Tail,Fin.addCases_left] using vv a b (fun e=>h (congrArg (Fin.castAdd f) e))
      · intro b _
        simpa only [Tail,Fin.addCases_left,Fin.addCases_right] using vf a b
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd k a≠j→RealConverges (fun t=>dot (Tail t (Fin.natAdd k a)) (Tail t j)) 0) ?_ ?_ j
      · intro b _
        have H := vf b a
        rw [show (fun t=>dot (V (σ t) b) (Z (σ t) (F a)))=(fun t=>dot (Z (σ t) (F a)) (V (σ t) b)) from funext (fun t=>dot_comm _ _)] at H
        simpa only [Tail,Fin.addCases_left,Fin.addCases_right] using H
      · intro b _
        simpa only [Tail,Fin.addCases_right] using dot0 (fun j=>L _ _ (Fzero a j)) (fun j=>L _ _ (Fzero b j))
  let M : Nat→Fin ((k+f)+1)→Fin (n+zdim)→R := fun t=>Fin.cases (U (σ t)) (Tail t)
  have all i j (ne : i≠j) : RealConverges (fun t=>dot (M t i) (M t j)) 0 := by
    revert ne
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases (fun h=>False.elim (h rfl)) (fun a _=>mixed a) j
    · refine Fin.cases (fun _=>?_) (fun b h=>cross a b (fun E=>h (congrArg Fin.succ E))) j
      rw [show (fun t=>dot (M t a.succ) (M t 0))=(fun t=>dot (M t 0) (M t a.succ)) from funext (fun t=>dot_comm _ _)]
      exact mixed a
  have H := target_dot_edges_of_compression M (fun _ : Fin ((k+f)+1)=>fun i : Fin 0=>Fin.elim0 i)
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
