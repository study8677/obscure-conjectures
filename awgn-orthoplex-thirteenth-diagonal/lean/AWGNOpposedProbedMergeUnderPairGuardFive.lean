import AWGNAntipodalFamilyRecycledProbedMergeFive
import AWGNOpposedMergeNegativeRayTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem opposed_probed_merge_under_pair_guard_five {m n f a e : Nat}
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+5)→R) (B : Fin 2→Fin 2→CentroidBlock m)
    (bg : ∀ i j,good (B i j)) (bd : ∀ i j a,B i j≠A a)
    (bdis : ∀ i j,i≠j→∀ u v,B i u≠B j v)
    (v : CentroidBlock m→Fin (n+5)→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j) (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (pc : ∀ i,PairCoveringCompactOnFive W W0 Z o good (B i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠A j) (fb : ∀ i j l,F i≠B j l)
    (fi : Function.Injective F)
    (gz : (pc 0).weight=0) (qp : 0<dot (pc 0).val (pc 0).val)
    (span : ∀ x : Fin (n+5)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→dot x (pc 0).val≤0→∃ c : R,0≤c ∧ ∀ j,x j= -(c*(pc 0).val j))
    (wp : 0<(pc 1).weight)
    (bc : R) (bc0 : 0≤bc) (bcL : ∀ j,(pc 1).val j= -(bc*(pc 0).val j))
    (fc : Fin f→R) (fc0 : ∀ i,0≤fc i)
    (fcL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (-(fc i*(pc 0).val j))) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let V := fun t i=>coordinates (fun j=>Z t (B i j)) ((pc i).α t)
    let hw := fr.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ,StrictSteps σ ∧
      (HasTargetDotEdges ((1+f)+1) (fun t=>Fin.cases (U (σ t))
        (Fin.addCases (m:=1) (fun _=>V (σ t) 1) (fun i=>Z (σ t) (F i)))) ∨
      (∃ Q : Nat→Fin (n+5)→R,∃ c : R,0<c ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (-(c*(pc 0).val j))) ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
          orthogonalResidual (W (σ t)) (hw (σ t)) (U (σ t)) j) (-(c*(pc 0).val j))) ∧
        RelativeScoreTail (fun t=>dot (U (σ t)) (V (σ t) 0))
          (fun t=>dot (Q t) (orthogonalResidual (fun i=>W (σ t) ((pc 0).p i)) ((pc 0).h (σ t)) (V (σ t) 0))) K ∧
        bc=0 ∧ (∀ i,fc i=0))) := by
  intro U V hw inv probe invL vL
  obtain ⟨σ,ss,P,Ω,x,Ω0,mx,xW,xE,xB,ΩL,xL,xGlobal,_ext,rel⟩ :=
    antipodal_family_with_recycled_probed_merge_five W W0 WL Z o good s K H Q S G sp fr A ag ai γ γp γm rate E
      B bg bd bdis v ω bz l lp lz pc F fg fd fb fi probe invL vL
  let L := fun (Y : Nat→R) (q : R) (h : RealConverges Y q)=>limit_along_strict_steps Y q h σ ss
  let z := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let P_B := fun t i=>orthogonalResidual (fun j=>W (σ t) ((pc i).p j)) ((pc i).h (σ t)) (V (σ t) i)
  let Bz := fun t i=>compactSiteWeight (fun _ : Fin 1=>P_B t i) 0
  let H0 := (Fin.castAdd f (0:Fin 2)).succ
  have isN : (0:Fin ((2+f)+1))≠H0 := Ne.symm (Fin.succ_ne_zero _)
  have extD : RelativeScoreTail (fun t=>dot (U (σ t)) (V (σ t) 0)) (fun t=>dot (P t) (P_B t 0)) K := by
    simpa only [H0,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left,P_B] using rel 0 H0 isN
  have zw i : RealConverges (fun t=>Bz t i) (pc i).weight := by
    simpa only [Bz,P_B,V,id] using L _ _ ((pc i).weightL)
  have zv i j : RealConverges (fun t=>Bz t i*P_B t i j) ((pc i).val j) := by
    simpa only [Bz,P_B,V,id] using L _ _ ((pc i).valL j)
  have pole : dot x (pc 0).val≤0 :=
    normalized_relative_pair_score_nonpositive _ P (fun t=>P_B t 0) z (fun t=>Bz t 0)
      K Ω (pc 0).weight x (pc 0).val extD (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>le_of_lt (compact_weight_positive _ _)) ΩL (zw 0) (by rw [gz,AwgnFieldToolkit.mul_zero]) xL (zv 0)
  obtain ⟨b,b0,xe⟩ := span x xW xE xB pole
  let embed : Fin ((1+f)+1)→Fin ((2+f)+1) := fun i=>
    ⟨if i.val=0 then 0 else i.val+1,by have H:=i.isLt;split <;> omega⟩
  have e0 : embed 0=0 := by apply Fin.ext;rfl
  have e1 (j : Fin 1) : embed (Fin.castAdd f j).succ=(Fin.castAdd f (1:Fin 2)).succ := by
    apply Fin.ext
    have eq : j=0 := Subsingleton.elim _ _
    subst j
    rfl
  have ef (j : Fin f) : embed (Fin.natAdd 1 j).succ=(Fin.natAdd 2 j).succ := by
    apply Fin.ext
    change (if (1+j.val)+1=0 then 0 else ((1+j.val)+1)+1)=(2+j.val)+1
    split <;> omega
  have embedInj : Function.Injective embed := by
    intro i j h
    have eq := congrArg Fin.val h
    change (if i.val=0 then 0 else i.val+1)=(if j.val=0 then 0 else j.val+1) at eq
    apply Fin.ext
    split at eq <;> split at eq <;> omega
  let raw : Nat→Fin ((1+f)+1)→Fin (n+5)→R := fun t=>Fin.cases (U (σ t))
    (Fin.addCases (m:=1) (fun _=>V (σ t) 1) (fun i=>Z (σ t) (F i)))
  let proj : Nat→Fin ((1+f)+1)→Fin (n+5)→R := fun t=>Fin.cases (P t)
    (Fin.addCases (m:=1) (fun _=>P_B t 1) (fun i=>Z (σ t) (F i)))
  let allRaw : Nat→Fin ((2+f)+1)→Fin (n+5)→R := fun t=>Fin.cases (U (σ t)) (Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i)))
  let allProj : Nat→Fin ((2+f)+1)→Fin (n+5)→R := fun t=>Fin.cases (P t) (Fin.addCases (P_B t) (fun i=>Z (σ t) (F i)))
  have er t i : raw t i=allRaw t (embed i) := by
    refine Fin.cases (motive:=fun i=>raw t i=allRaw t (embed i)) ?_ ?_ i
    · rw [e0];rfl
    · intro j
      refine Fin.addCases (m:=1) (n:=f) (motive:=fun j=>raw t j.succ=allRaw t (embed j.succ)) ?_ ?_ j
      · intro j;simp only [e1,raw,allRaw,Fin.cases_succ,Fin.addCases_left]
      · intro j;simp only [ef,raw,allRaw,Fin.cases_succ,Fin.addCases_right]
  have ep' t i : proj t i=allProj t (embed i) := by
    refine Fin.cases (motive:=fun i=>proj t i=allProj t (embed i)) ?_ ?_ i
    · rw [e0];rfl
    · intro j
      refine Fin.addCases (m:=1) (n:=f) (motive:=fun j=>proj t j.succ=allProj t (embed j.succ)) ?_ ?_ j
      · intro j;simp only [e1,proj,allProj,Fin.cases_succ,Fin.addCases_left]
      · intro j;simp only [ef,proj,allProj,Fin.cases_succ,Fin.addCases_right]
  have rel' i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (raw t i) (raw t j)) (fun t=>dot (proj t i) (proj t j)) K := by
    simp only [er,ep']
    exact rel (embed i) (embed j) (fun h=>ne (embedInj h))
  let w : Nat→Fin ((1+f)+1)→R := fun t=>Fin.cases (z t)
    (Fin.addCases (m:=1) (fun _=>compactSiteWeight (fun _ : Fin 1=>P_B t 1) 0) (fun _ : Fin f=>1))
  let g : Fin ((1+f)+1)→R := Fin.cases Ω (Fin.addCases (m:=1) (fun _=>(pc 1).weight) (fun _ : Fin f=>1))
  let c : Fin ((1+f)+1)→R := Fin.cases b (Fin.addCases (m:=1) (fun _=>bc) fc)
  have w0 t i : 0≤w t i := by
    refine Fin.cases (motive:=fun i=>0≤w t i) (le_of_lt (compact_weight_positive _ _)) ?_ i
    intro j
    refine Fin.addCases (motive:=fun j=>0≤w t j.succ) ?_ ?_ j
    · intro j;simpa only [w,Fin.cases_succ,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>P_B t 1) 0)
    · intro j;simp only [w,Fin.cases_succ,Fin.addCases_right];grind only
  have c0 i : 0≤c i := by
    refine Fin.cases (motive:=fun i=>0≤c i) b0 ?_ i
    intro j
    exact Fin.addCases (motive:=fun j=>0≤c j.succ)
      (fun i=>by simpa only [c, Fin.cases_succ, Fin.addCases_left] using bc0)
      (fun i=>by simpa only [c, Fin.cases_succ, Fin.addCases_right] using fc0 i) j
  have gP (i : Fin (1+f)) : 0<g i.succ := Fin.addCases (motive:=fun i=>0<g i.succ)
    (fun j=>by simpa only [g,Fin.cases_succ,Fin.addCases_left] using wp)
    (fun _=>by simp only [g,Fin.cases_succ,Fin.addCases_right];grind only) i
  have wL i : RealConverges (fun t=>w t i) (g i) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>w t i) (g i)) ΩL ?_ i
    intro j
    refine Fin.addCases (motive:=fun j=>RealConverges (fun t=>w t j.succ) (g j.succ)) ?_ ?_ j
    · intro i
      simpa only [w,g,Fin.cases_succ,Fin.addCases_left,Bz] using zw 1
    · intro i
      simpa only [w,g,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)
  have pL i j : RealConverges (fun t=>w t i*proj t i j) (-(c i*(pc 0).val j)) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>w t i*proj t i j) (-(c i*(pc 0).val j))) ?_ ?_ i
    · change RealConverges (fun t=>z t*P t j) (-(b*(pc 0).val j))
      rw [←xe]
      exact xL j
    · intro h
      refine Fin.addCases (motive:=fun h=>RealConverges (fun t=>w t h.succ*proj t h.succ j) (-(c h.succ*(pc 0).val j))) ?_ ?_ h
      · intro i
        simpa only [w,proj,c,Fin.cases_succ,Fin.addCases_left,bcL,Bz] using zv 1 j
      · intro i
        simpa only [w,proj,c,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using L _ _ (fcL i j)
  have nonzero : g 0=0→∃ j,-(c 0*(pc 0).val j)≠0 := by
    intro h
    classical
    by_cases H : ∃ j,-(c 0*(pc 0).val j)≠0
    · exact H
    · have X : x=(fun _=>0) := funext (fun j=>by
        rw [xe]
        exact Classical.byContradiction (fun n=>H ⟨j,n⟩))
      change Ω=0 at h
      rw [h,X] at mx
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mx
      grind only
  refine ⟨σ,ss,?_⟩
  rcases guarded_first_macro_negative_ray_branch raw proj K w g c ((pc 0).val) qp w0 Ω0 c0 gP nonzero wL pL rel' with E|⟨gz,bp,rest⟩
  · exact Or.inl E
  · have oz : Ω=0 := gz
    have bz : 0<b := bp
    exact Or.inr ⟨P,b,bz,by simpa only [oz] using ΩL,fun j=>by rw [←xe j]; exact xL j,fun j=>by rw [←xe j];exact xGlobal j,extD,
      (by simpa only [c,Fin.cases_succ,Fin.addCases_left] using rest (Fin.castAdd f (0:Fin 1))),
      (fun i=>by simpa only [c,Fin.cases_succ,Fin.addCases_right] using rest (Fin.natAdd 1 i))⟩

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
