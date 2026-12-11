import AWGNAppendGuardFamilySizedWitness
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNCompactNormalCodimNoExtraGuards
import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNThreeRayPlaneCircuit
import AWGNFourteenthLoneGuardTriangleDispatch
import AWGNCompactNormalPlaneNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_compact_remaining_guards {m n f h c e r : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {l : Fin c→Fin B.b} (H : LowSomeGuardsInitialActivationSevenResidual B i j l P y)
    (dim : (B.k i+c)+B.k j+r=7) (dr : r=e+1)
    (d : Fin e→Fin B.b) (di : Function.Injective d) (dl : ∀ u k,l u≠d k)
    (guardCross : ∀ u k,dot (v (B.D (l u))) (v (B.D (d k)))=0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
    ∃ R0 : HistoricalCompactOn H.stage P.W0 ω v σ,
    let ρ := fun t=>H.stage.σ (σ t)
    let p := (P.cov j).pk
    let F : Fin (e+f)→CentroidBlock m := Fin.addCases (fun k=>B.D (d k)) B.F
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.activatesSomeSites i l a)) (H.stage.θ (σ t))
    let C := fun t=>coordinates (fun a=>Z (ρ t) (B.A j a)) (p.α (ρ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.block.p a)) (R0.block.hp t) (U t)
    let T := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (p.p a)) (p.h (ρ t)) (C t)
    let Raw : Nat→Fin (2+(e+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>C t)) (fun a=>Z (ρ t) (F a))
    let Pr : Nat→Fin (2+(e+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (Q t) (fun _ : Fin 1=>T t)) (fun a=>Z (ρ t) (F a))
    let g : Fin (2+(e+f))→R := Fin.addCases (Fin.cases R0.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin e=>0) (fun _ : Fin f=>1))
    let V : Fin (2+(e+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (d k))) y)
    Nonempty (DependentSizedSubtargetWitness (2+e) (fun D=>D∈base) Z B.F (f+1)) ∨
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Pr t a) (Pr t b)) K) ∧
     ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(e+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤r ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=r→∀ j,(∀ i,I i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0)) := by
  classical
  let good := fun D=>D∈base
  obtain ⟨σ,ss,⟨R0⟩⟩ := H.stage.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  refine ⟨σ,ss,R0,?_⟩
  let ρ := fun t=>H.stage.σ (σ t)
  let p := (P.cov j).pk
  let F := Fin.addCases (motive:=fun _=>CentroidBlock m) (fun k=>B.D (d k)) B.F
  let U := fun t=>coordinates (fun a=>Z (ρ t) (B.activatesSomeSites i l a)) (H.stage.θ (σ t))
  let C := fun t=>coordinates (fun a=>Z (ρ t) (B.A j a)) (p.α (ρ t))
  let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.block.p a)) (R0.block.hp t) (U t)
  let T := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (p.p a)) (p.h (ρ t)) (C t)
  let Raw : Nat→Fin (2+(e+f))→Fin (n+7)→R :=
    fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>C t)) (fun a=>Z (ρ t) (F a))
  let Pr : Nat→Fin (2+(e+f))→Fin (n+7)→R :=
    fun t=>Fin.addCases (Fin.cases (Q t) (fun _ : Fin 1=>T t)) (fun a=>Z (ρ t) (F a))
  let g : Fin (2+(e+f))→R := Fin.addCases (Fin.cases R0.weight (fun _ : Fin 1=>p.weight))
    (Fin.addCases (fun _ : Fin e=>0) (fun _ : Fin f=>1))
  let V : Fin (2+(e+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.val (fun _ : Fin 1=>p.val))
    (Fin.addCases (fun k=>v (B.D (d k))) y)
  let A := B.activatesSomeSites i l
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let pc := p.rebase ρ rs
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have yall u a : dot (v (B.A j a)) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (B.A j a))
    (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (B.A j a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.A j a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) a
  let E := B.activatesSomeProbes i l
  let tail := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let EE := joinVectors E tail
  have EI : CoordinateIndependent EE := AwgnFieldProjection.independent_orthogonal_join E tail H.pInd
    (B.tail_independent j) (fun a b=>H.pTail a b.succ)
  have EW a b : dot (P.W0 a) (EE b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (EE b)=0)
    (fun b=>by simpa only [EE,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by
      simp only [EE,joinVectors,Fin.addCases_right,tail]
      exact geom.2.1 _ (B.am j b.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j b.succ)) a) b
  let G0 := joinVectors P.W0 EE
  let ed : n+(7-r)=n+((B.k i+c)+B.k j) := by omega
  let G := fun a : Fin (n+(7-r))=>G0 (Fin.cast ed a)
  have Gi : CoordinateIndependent G := independent_rows_cast ed _
    (AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 EI EW)
  have Gn x (xw : ∀ a,dot (P.W0 a) x=0) (xe : ∀ a,dot (E a) x=0)
      (xt : ∀ a,dot (tail a) x=0) a : dot (G a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (G0 a) x=0)
      (fun a=>by simpa only [G0,joinVectors,Fin.addCases_left] using xw a)
      (fun a=>Fin.addCases (motive:=fun a=>dot (G0 (Fin.natAdd n a)) x=0)
        (fun a=>by simpa only [G0,EE,joinVectors,Fin.addCases_right,Fin.addCases_left] using xe a)
        (fun a=>by simpa only [G0,EE,joinVectors,Fin.addCases_right] using xt a) a) (Fin.cast ed a)
  have Gd k a : dot (G a) (v (B.D (d k)))=0 :=
    Gn _ (fun a=>geom.2.1 _ (B.dm (d k)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (d k))) a)
      (fun a=>H.pD (d k) (fun u=>dl u k) a (fun u=>guardCross u k))
      (fun a=>B.ed j a.succ (d k)) a
  have xT a : dot (tail a) R0.val=0 :=
    R0.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) H.jdis (B.l j) (B.lp j) (B.lz j) a.succ
  have vo u a : dot (G a) (V u)=0 := by
    refine Fin.addCases (motive:=fun u=>dot (G a) (V u)=0) ?_ ?_ u
    · intro l
      refine Fin.cases (motive:=fun l=>dot (G a) (V (Fin.castAdd (e+f) l))=0) ?_ ?_ l
      · exact Gn R0.val R0.orthW R0.orthE xT a
      · intro _
        simpa only [V,Fin.addCases_left,Fin.cases_succ] using Gn p.val p.Wval H.pJ (fun b=>p.Aval b.succ) a
    · intro l
      refine Fin.addCases (motive:=fun l=>dot (G a) (V (Fin.natAdd 2 l))=0) ?_ ?_ l
      · intro k
        simpa only [V,Fin.addCases_right,Fin.addCases_left] using Gd k a
      · intro l
        simpa only [V,Fin.addCases_right] using Gn (y l)
          (fun b=>geom.2.2 _ (B.fm l) _ (yl l) b) (fun j=>H.pY j l) (fun b=>yall l b.succ) a
  have ca a b : B.A j a≠A b := H.jdis a b
  have dg k b : B.D (d k)≠A b := H.ddis (d k) (fun u=>dl u k) b
  let Fg := fun k=>B.D (d k)
  have fm u : good (F u) := Fin.addCases (motive:=fun u=>good (F u))
    (fun k=>by simpa only [F,Fin.addCases_left] using B.dm (d k))
    (fun k=>by simpa only [F,Fin.addCases_right] using B.fm k) u
  have fi : Function.Injective F := fin_join_injective_disjoint Fg B.F (fun _ _ eq=>di (B.di eq)) B.fi (fun k f=>B.df (d k) f)
  let ar : Fin 2→Nat := Fin.cases ((B.k i+1)+c) (fun _ : Fin 1=>B.k j+1)
  let AA : (u : Fin 2)→Fin (ar u)→CentroidBlock m := Fin.cases (motive:=fun u=>Fin (ar u)→CentroidBlock m) A (fun _=>B.A j)
  let la : Nat→(u : Fin 2)→Fin (ar u)→R := fun t=>Fin.cases (motive:=fun u=>Fin (ar u)→R)
    (H.stage.θ (σ t)) (fun _=>pc.α t)
  let prep : ∀ u,PreparedBlockCrossBudget (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.S
    (AA u) (fun t=>la t u) := Fin.cases
      (motive:=fun u=>PreparedBlockCrossBudget _ _ P.o good _ K P.S (AA u) (fun t=>la t u))
      R0.block (fun _=>pc.asPrepared (fun t=>sp (ρ t)))
  have aa u : ∀ a,good (AA u a) := Fin.cases (motive:=fun u=>∀ a,good (AA u a)) H.mem (fun _=>B.am j) u
  have dd u v (ne : u≠v) : ∀ a b,AA u a≠AA v b := by
    revert ne
    refine Fin.cases (motive:=fun u=>u≠v→∀ a b,AA u a≠AA v b) ?_ ?_ u
    · exact Fin.cases (motive:=fun v=>0≠v→∀ a b,AA 0 a≠AA v b)
        (fun h=>(h rfl).elim) (fun _ _ a b=>Ne.symm (ca b a)) v
    · intro u
      exact Fin.cases (motive:=fun v=>u.succ≠v→∀ a b,AA u.succ a≠AA v b)
        (fun _=>ca) (fun b no=> (no (congrArg Fin.succ (Subsingleton.elim u b))).elim) v
  have fa u vl : ∀ a,F u≠AA vl a := by
    refine Fin.cases (motive:=fun vl=>∀ a,F u≠AA vl a) ?_ ?_ vl
    · exact Fin.addCases (motive:=fun u=>∀ a,F u≠AA 0 a)
        (fun k a=>by rw [show F _=B.D (d k) from Fin.addCases_left k];change B.D (d k)≠A a;exact dg k a)
        (fun k a=>by rw [show F _=B.F k from Fin.addCases_right k];change B.F k≠A a;exact H.fdis k a) u
    · intro l
      exact Fin.addCases (motive:=fun u=>∀ a,F u≠AA l.succ a)
        (fun k a=>by rw [show F _=B.D (d k) from Fin.addCases_left k];change B.D (d k)≠B.A j a;exact B.da (d k) j a)
        (fun k a=>by rw [show F _=B.F k from Fin.addCases_right k];change B.F k≠B.A j a;exact B.fa k j a) u
  have laP t u : ∀ a,0≤la t u a := Fin.cases (motive:=fun u=>∀ a,0≤la t u a)
    (fun a=>le_of_lt (H.stage.tp (σ t) a)) (fun _ a=>le_of_lt (pc.ap t a)) u
  have laM t u : finSum (la t u)=1 := Fin.cases (motive:=fun u=>finSum (la t u)=1)
    (H.stage.tm (σ t)) (fun _=>pc.am t) u
  have relative := prepared_block_family_relative_scores ar (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) AA aa dd la laP laM prep F fm fa
    (fun t a b ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fm a) (fm b) (fun e=>ne (fi e)))
  have rel u v (ne : u≠v) : RelativeScoreTail (fun t=>dot (Raw t u) (Raw t v)) (fun t=>dot (Pr t u) (Pr t v)) K := by
    have Araw t : (fun a=>coordinates (fun b=>Z (ρ t) (AA a b)) (la t a))=Fin.cases (U t) (fun _ : Fin 1=>C t) := by
      funext a
      exact Fin.cases (motive:=fun a=>coordinates (fun b=>Z (ρ t) (AA a b)) (la t a)=Fin.cases (U t) (fun _ : Fin 1=>C t) a)
        rfl (fun _=>rfl) a
    have Apr t : (fun a=>orthogonalResidual (fun b=>P.W (ρ t) ((prep a).p b)) ((prep a).hp t)
        (coordinates (fun b=>Z (ρ t) (AA a b)) (la t a)))=Fin.cases (Q t) (fun _ : Fin 1=>T t) := by
      funext a
      exact Fin.cases (motive:=fun a=>orthogonalResidual (fun b=>P.W (ρ t) ((prep a).p b)) ((prep a).hp t)
        (coordinates (fun b=>Z (ρ t) (AA a b)) (la t a))=Fin.cases (Q t) (fun _ : Fin 1=>T t) a) rfl (fun _=>rfl) a
    simpa only [Araw,Apr,Raw,Pr] using relative u v ne
  let wG := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z (ρ t) (B.D (d k))) 0
  let wQ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let wT := fun t=>compactSiteWeight (fun _ : Fin 1=>T t) 0
  let wt : Nat→Fin (2+(e+f))→R := fun t=>Fin.addCases (Fin.cases (wQ t) (fun _ : Fin 1=>wT t))
    (Fin.addCases (wG t) (fun _ : Fin f=>1))
  have wg0 k : RealConverges (fun t=>wG t k) 0 := Lρ _ _ (B.dz (d k) ▸ P.iw _ (B.dm (d k)))
  have gp k : ∃ a,v (B.D (d k)) a≠0 := by
    apply Classical.byContradiction
    intro no
    have e a : v (B.D (d k)) a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
    let c : Fin B.b→R := fun j=>if j=d k then 1 else 0
    have zero a : coordinates (fun j=>v (B.D j)) c a=0 := by
      change finSum (fun j=>c j*v (B.D j) a)=0
      have eq : (fun j=>c j*v (B.D j) a)=(fun _=>0) := by
        funext j
        by_cases q : j=d k
        · subst j;rw [e a,AwgnFieldToolkit.mul_zero]
        · simp only [c,q,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have E := B.dd c zero (d k)
    simp only [c,ite_true] at E
    grind only
  have wp t u : 0<wt t u := by
    refine Fin.addCases (motive:=fun u=>0<wt t u) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>0<wt t (Fin.castAdd (e+f) u))
        (by simpa only [wt,Fin.addCases_left,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>Q t) 0)
        (fun _=>by simpa only [wt,Fin.addCases_left,Fin.cases_succ] using compact_weight_positive (fun _ : Fin 1=>T t) 0) u
    · intro u
      exact Fin.addCases (motive:=fun u=>0<wt t (Fin.natAdd 2 u))
        (fun k=>by simpa only [wt,Fin.addCases_right,Fin.addCases_left] using
          compact_weight_positive (fun _ : Fin 1=>Z (ρ t) (B.D (d k))) 0)
        (fun _=>by simp only [wt,Fin.addCases_right];grind only) u
  have nz u : g u=0→∃ a,V u a≠0 := by
    refine Fin.addCases (motive:=fun u=>g u=0→∃ a,V u a≠0) ?_ ?_ u
    · intro u
      refine Fin.cases (motive:=fun u=>g (Fin.castAdd (e+f) u)=0→∃ a,V (Fin.castAdd (e+f) u) a≠0) ?_ ?_ u
      · intro z
        have H0 : ∃ a,R0.val a≠0 := by
          apply Classical.byContradiction
          intro no
          have E : R0.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
          have M := R0.mass
          change R0.weight=0 at z
          rw [z,E] at M
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at M
          grind only
        simpa only [V,Fin.addCases_left,Fin.cases_zero] using H0
      · intro b z
        simpa only [V,Fin.addCases_left,Fin.cases_succ] using physical_covering_val_nonzero_of_weight_zero p
          (by simpa only [g,Fin.addCases_left,Fin.cases_succ] using z)
    · intro u
      exact Fin.addCases (motive:=fun u=>g (Fin.natAdd 2 u)=0→∃ a,V (Fin.natAdd 2 u) a≠0)
        (fun k _=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using gp k)
        (fun _ z=>by simp only [g,Fin.addCases_right] at z;grind only) u
  have wl u : RealConverges (fun t=>wt t u) (g u) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u) (g u)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (e+f) u)) (g (Fin.castAdd (e+f) u)))
        (by simpa only [wt,g,Fin.addCases_left,Fin.cases_zero] using R0.limW)
        (fun _=>by simpa only [wt,g,Fin.addCases_left,Fin.cases_succ,wT,T,C,id] using Lρ _ _ p.weightL) u
    · intro u
      exact Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)) (g (Fin.natAdd 2 u)))
        (fun k=>by simpa only [wt,g,Fin.addCases_right,Fin.addCases_left] using wg0 k)
        (fun _=>by simpa only [wt,g,Fin.addCases_right] using limit_const (1:R)) u
  have vl u a : RealConverges (fun t=>wt t u*Pr t u a) (V u a) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u*Pr t u a) (V u a)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (e+f) u)*Pr t (Fin.castAdd (e+f) u) a) (V (Fin.castAdd (e+f) u) a))
        (by simpa only [wt,Pr,V,Fin.addCases_left,Fin.cases_zero] using R0.limV a)
        (fun _=>by simpa only [wt,Pr,V,Fin.addCases_left,Fin.cases_succ,wT,T,C,id] using Lρ _ _ (p.valL a)) u
    · intro u
      exact Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)*Pr t (Fin.natAdd 2 u) a) (V (Fin.natAdd 2 u) a))
        (fun k=>by simpa only [wt,Pr,V,F,Fin.addCases_right,Fin.addCases_left] using Lρ _ _ (P.iv _ (B.dm (d k)) a))
        (fun u=>by simpa only [wt,Pr,V,F,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u a)) u
  have dim' : (n+(7-r))+r=n+7 := by omega
  let render := fun (x : Fin (n+7)→R) (j : Fin ((n+(7-r))+r))=>x (Fin.cast dim' j)
  have rew (x y : Fin (n+7)→R) : dot (render x) (render y)=dot x y :=
    finSum_cast_real dim' (fun j=>x j*y j)
  have back (j : Fin (n+7)) : Fin.cast dim' (Fin.cast dim'.symm j)=j := Fin.ext rfl
  have Gi' : CoordinateIndependent (fun j=>render (G j)) := by
    intro v l i
    apply Gi v _ i
    intro j
    have b := l (Fin.cast dim'.symm j)
    simpa only [render,back] using b
  have result := compact_normal_codim_no_extra_guards (fun j=>render (G j)) Gi'
    (fun t k=>render (Raw t k)) (fun t k=>render (Pr t k)) K wt g (fun k=>render (V k))
    (fun a b=>by simpa only [rew] using vo a b) wp
    (fun j z=>let ⟨k,nk⟩:=nz j z; ⟨Fin.cast dim'.symm k,by simpa only [render,back] using nk⟩)
    wl (fun i j=>vl i (Fin.cast dim' j)) (fun i j ne=>by simpa only [rew] using rel i j ne)
  rcases result with good'|⟨a,I,c',lo,hi,ii,iz,cp,cz,bs,orth,full⟩
  · left
    let ar' : Fin 2→Nat := Fin.cases (B.k i+c) (fun _ : Fin 1=>B.k j)
    have qt u : ar' u+1=ar u := Fin.cases (motive:=fun u=>ar' u+1=ar u) (by dsimp [ar',ar];omega) (fun _=>rfl) u
    let I := fun u (a : Fin (ar' u+1))=>Fin.cast (qt u) a
    let AT := fun u a=>AA u (I u a)
    let LT := fun t u a=>la t u (I u a)
    have Dd k u : ∀ a,B.D (d k)≠AA u a := Fin.cases (motive:=fun u=>∀ a,B.D (d k)≠AA u a) (dg k) (fun _=>B.da (d k) j) u
    have ed' : HasTargetDotEdges (2+(e+f)-r) Raw := by
      rcases good' with ⟨L,H⟩
      exact ⟨L,by simpa only [rew] using H⟩
    have ed : HasTargetDotEdges (f+1) Raw := by simpa only [show 2+(e+f)-r=f+1 by omega] using ed'
    have Xeq t : (fun u=>coordinates (fun a=>Z (ρ t) (AT u a)) (LT t u))=
        Fin.cases (U t) (fun _ : Fin 1=>C t) := by
      funext u a
      have ee := cast_fin_sum (qt u) (fun b=>la t u b*Z (ρ t) (AA u b) a)
      change coordinates (fun a=>Z (ρ t) (AT u a)) (LT t u) a=_
      refine ee.trans ?_
      exact Fin.cases (motive:=fun u=>finSum (fun b=>la t u b*Z (ρ t) (AA u b) a)=
        Fin.cases (motive:=fun _=>Fin (n+7)→R) (U t) (fun _ : Fin 1=>C t) u a)
        rfl (fun _=>rfl) u
    have Feq t : (fun a=>Z (ρ t) (F a))=Fin.addCases (fun k=>Z (ρ t) (B.D (d k))) (fun a=>Z (ρ t) (B.F a)) := by
      funext a
      exact Fin.addCases (motive:=fun a=>Z (ρ t) (F a)=Fin.addCases
        (motive:=fun _=>Fin (n+7)→R) (fun k=>Z (ρ t) (B.D (d k))) (fun a=>Z (ρ t) (B.F a)) a)
        (fun k=>by simp only [F,Fin.addCases_left]) (fun k=>by simp only [F,Fin.addCases_right]) a
    refine append_guard_family_sized_witness ar' good Z B.F AT (fun k=>B.D (d k))
      (fun u a=>aa u (I u a)) (fun k=>B.dm (d k)) (fun k u a=>Dd k u (I u a))
      (fun _ _ h=>di (B.di h)) (fun u v ne a b=>dd u v ne (I u a) (I v b))
      (fun u a b=>by simpa only [F,Fin.addCases_right,AT] using Ne.symm (fa (Fin.natAdd e b) u (I u a))) (fun k=>B.df (d k)) ρ rs LT
      (fun t u a=>laP t u (I u a)) (fun t u=>(cast_fin_sum (qt u) (la t u)).trans (laM t u)) ?_
    simpa only [Xeq,←Feq] using ed
  · right
    refine ⟨rel,a,I,c',lo,hi,ii,iz,cp,?_,?_,?_,?_⟩
    · funext j
      have h := congrFun cz (Fin.cast dim'.symm j)
      simpa only [coordinates,render,back] using h
    · intro j v h
      apply bs j v
      intro k
      exact h (Fin.cast dim' k)
    · intro j out k
      simpa only [rew] using orth j out k
    · intro ar j out
      obtain ⟨p,z,l⟩ := full ar j out
      refine ⟨p,funext (fun k=>?_),fun k=>?_⟩
      · simpa only [render,back] using congrFun z (Fin.cast dim'.symm k)
      · simpa only [render,back] using l (Fin.cast dim'.symm k)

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
