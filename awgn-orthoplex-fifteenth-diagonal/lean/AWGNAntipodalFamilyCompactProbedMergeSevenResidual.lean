import AWGNCompactProfileOfFixedProbeMerge
import AWGNPairCoveringOverlapScoresUniversalResidual
import AWGNThreePairMergeEntryRates
import AWGNThreePairsCompactLine
import AWGNPositiveDependencyClosesProbedMerge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem relative_score_tail_along_strict_stepsSevenResidual (U P : Nat→R) (K : R)
    (σ : Nat→Nat) (ss : StrictSteps σ) (rel : RelativeScoreTail U P K) :
    RelativeScoreTail (fun t=>U (σ t)) (fun t=>P (σ t)) K := by
  obtain ⟨cap,e,b,e0,b0,eL,bL,E⟩ := rel
  exact ⟨fun t=>cap _,(fun t=>e (σ t)),(fun t=>b (σ t)),(fun t=>e0 _),(fun t=>b0 _),
    limit_along_strict_steps _ _ eL σ ss,limit_along_strict_steps _ _ bL σ ss,fun t=>E _⟩

set_option maxHeartbeats 8000000 in
theorem antipodal_family_with_compact_probed_merge_sevenResidual {m n f k a e : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+7)→R) (B : Fin k→Fin 2→CentroidBlock m)
    (bg : ∀ i j,good (B i j)) (bd : ∀ i j a,B i j≠A a)
    (bdis : ∀ i j,i≠j→∀ u v,B i u≠B j v)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (l : Fin k→Fin 2→R) (lp : ∀ i j,0<l i j) (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (pc : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o good (B i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠A j) (fb : ∀ i j l,F i≠B j l)
    (fi : Function.Injective F) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let V := fun t i=>coordinates (fun j=>Z t (B i j)) ((pc i).α t)
    let hw := fr.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ,StrictSteps σ ∧ ∃ P : Nat→Fin (n+7)→R,∃ Ω : R,∃ x : Fin (n+7)→R,
      0≤Ω ∧ Ω+coordSize x=1 ∧ (∀ i,dot (W0 i) x=0) ∧ (∀ i,dot (E i) x=0) ∧
      (∀ i j,dot (v (B i j)) x=0) ∧
      RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) Ω ∧
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (x j)) ∧
      (∀ D,good D→(∀ i,D≠A i)→RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) D))
        (fun t=>dot (P t) (Z (σ t) D)) K) ∧
      let Pr : Nat→Fin k→Fin (n+7)→R := fun t k=>orthogonalResidual (fun i=>W (σ t) ((pc k).p i))
        ((pc k).h (σ t)) (V (σ t) k)
      let M : Nat→Fin ((k+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (U (σ t))
        (Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i)))
      let N : Nat→Fin ((k+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (P t)
        (Fin.addCases (Pr t) (fun i=>Z (σ t) (F i)))
      ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (N t i) (N t j)) K := by
  intro U V hw inv probe invL vL
  obtain ⟨r,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W hw o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,Ω0,xmass,xW,xE,xB,ΩL,xL,a,b,a0,b0,aL,bL,err,axis⟩ :=
    positive_dependency_compact_profile_of_fixed_probe_merge (fun _ : Fin k=>1) W W0 WL Z o good s K H Q S G sp fr A ag
      (fun i j e=>ai e) p loc pi po co hp γ γp γm rate E B bg bd v ω bz l lp lz probe invL vL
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
  have UE D (dg : good D) (dis : ∀ i,D≠A i) :
      RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) D)) (fun t=>dot (P t) (Z (σ t) D)) K :=
    ⟨fun t=>(err t _ dg dis).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,
      aL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ dg dis).2⟩
  let Tail : Nat→Fin (k+f)→Fin (n+7)→R := fun t=>Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i))
  let PTail : Nat→Fin (k+f)→Fin (n+7)→R := fun t=>Fin.addCases (Qr t) (fun i=>Z (σ t) (F i))
  have mixed i : RelativeScoreTail (fun t=>dot (U (σ t)) (Tail t i)) (fun t=>dot (P t) (PTail t i)) K :=
    Fin.addCases (motive:=fun i=>RelativeScoreTail (fun t=>dot (U (σ t)) (Tail t i))
      (fun t=>dot (P t) (PTail t i)) K)
      (fun a=>by simpa only [Tail,PTail,Fin.addCases_left] using UV a)
      (fun b=>by simpa only [Tail,PTail,Fin.addCases_right] using UE (F b) (fg b) (fd b)) i
  have vf k i : RelativeScoreTail (fun t=>dot (V (σ t) k) (Z (σ t) (F i)))
      (fun t=>dot (Qr t k) (Z (σ t) (F i))) K :=
    relative_score_tail_along_strict_stepsSevenResidual _ _ _ σ ss (covering_pair_external_relative_universalResidual (pc k) (F i) (fg i) (fb i k))
  have vv i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (V (σ t) i) (V (σ t) j))
      (fun t=>dot (Qr t i) (Qr t j)) K :=
    relative_score_tail_along_strict_stepsSevenResidual _ _ _ σ ss
      (covering_pair_relative_cross_universalResidual (pc i) (pc j) (bg j) (bdis j i (Ne.symm ne)) (fun t=>le_of_lt (sp t)))
  have cross i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Tail t i) (Tail t j)) (fun t=>dot (PTail t i) (PTail t j)) K := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (Tail t i) (Tail t j))
      (fun t=>dot (PTail t i) (PTail t j)) K) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RelativeScoreTail (fun t=>dot (Tail t (Fin.castAdd f a)) (Tail t j))
        (fun t=>dot (PTail t (Fin.castAdd f a)) (PTail t j)) K) ?_ ?_ j
      · intro b h
        simpa only [Tail,PTail,Fin.addCases_left] using vv a b (fun e=>h (congrArg (Fin.castAdd f) e))
      · intro b _
        simpa only [Tail,PTail,Fin.addCases_left,Fin.addCases_right] using vf a b
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd k a≠j→RelativeScoreTail (fun t=>dot (Tail t (Fin.natAdd k a)) (Tail t j))
        (fun t=>dot (PTail t (Fin.natAdd k a)) (PTail t j)) K) ?_ ?_ j
      · intro b _
        simpa only [Tail,PTail,Fin.addCases_left,Fin.addCases_right] using relative_score_tail_swap_dot _ _ _ _ K (vf b a)
      · intro b ne
        have dis : F a≠F b := fun e=>ne (congrArg (Fin.natAdd k) (fi e))
        let score := fun t=>dot (Z (σ t) (F a)) (Z (σ t) (F b))
        have cap : ∀ t,score t≤K := fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg a) (fg b) dis
        have H : RelativeScoreTail score score K :=
          ⟨cap,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,limit_const 0,limit_const 0,
            fun t=>by unfold realAbs;split <;> grind only⟩
        simpa only [Tail,PTail,Fin.addCases_right] using H
  let M : Nat→Fin ((k+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (U (σ t)) (Tail t)
  let N : Nat→Fin ((k+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (P t) (PTail t)
  have all i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (N t i) (N t j)) K := by
    revert ne
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases (fun h=>False.elim (h rfl)) (fun a _=>mixed a) j
    · refine Fin.cases (fun _=>?_) (fun b h=>cross a b (fun E=>h (congrArg Fin.succ E))) j
      exact relative_score_tail_swap_dot _ _ _ _ K (mixed a)
  exact ⟨σ,ss,P,Ω,x,Ω0,xmass,xW,xE,xB,ΩL,xL,UE,all⟩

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
