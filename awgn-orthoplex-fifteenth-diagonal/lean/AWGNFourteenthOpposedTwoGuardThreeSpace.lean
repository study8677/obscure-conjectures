import AWGNAppendGuardFamilySizedWitness
import AWGNAppendGuardSizedWitness
import AWGNFourteenthOpposedNormalPlaneFrame
import AWGNCompactNormalDimensionNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_three_space {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let ρ := fun t=>R0.σ t+H.J
    let p := (P.cov k).pk
    let F : Fin (B.b+f)→CentroidBlock m := Fin.addCases B.D B.F
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let C := fun t=>coordinates (fun a=>Z (ρ t) (B.A k a)) (p.α (ρ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
    let T := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (p.p a)) (p.h (ρ t)) (C t)
    let Raw : Nat→Fin (2+(B.b+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>C t)) (fun a=>Z (ρ t) (F a))
    let Pr : Nat→Fin (2+(B.b+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (Q t) (fun _ : Fin 1=>T t)) (fun a=>Z (ρ t) (F a))
    let g : Fin (2+(B.b+f))→R := Fin.addCases (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.x (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun d=>v (B.D d)) y)
    Nonempty (DependentSizedSubtargetWitness (2+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Pr t a) (Pr t b)) K) ∧
     ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(B.b+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=3→∀ j,(∀ i,I i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0)) := by
  intro ρ p F U C Q T Raw Pr g V
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let pc := p.rebase ρ rs
  obtain ⟨G,Gi,Gn,Gd⟩ := H.opposed_plane_frame ki kj rank qd yl
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have yall u a : dot (v (B.A k a)) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (B.A k a))
    (B.l k) (B.lp k) (B.lz k) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (B.A k a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.A k a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [B.az] using P.iw _ (B.am k a))
      (P.iv _ (B.am k a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k a) (B.fm u) (Ne.symm (B.fa u k a)))) a
  have normy (l : Fin f) a : dot (G a) (y l)=0 :=
    Gn (y l) (fun b=>geom.2.2 _ (B.fm l) _ (yl l) b) (fun j=>H.pY j l) (fun b=>yall l b.succ) a
  have vo u a : dot (G a) (V u)=0 := by
    refine Fin.addCases (motive:=fun u=>dot (G a) (V u)=0) ?_ ?_ u
    · intro l
      refine Fin.cases (motive:=fun l=>dot (G a) (V (Fin.castAdd (B.b+f) l))=0) ?_ ?_ l
      · exact Gn R0.x R0.xW R0.xE (fun b=>R0.xB 0 b.succ) a
      · intro _
        simpa only [V,Fin.addCases_left,Fin.cases_succ] using Gn p.val p.Wval (fun l=>H.pOther l k ki kj) (fun b=>p.Aval b.succ) a
    · intro l
      exact Fin.addCases (m:=B.b) (n:=f) (motive:=fun l=>dot (G a) (V (Fin.natAdd 2 l))=0)
        (fun d=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using Gd a d)
        (fun l=>by simpa only [V,Fin.addCases_right] using normy l a) l
  have ca a b : B.A k a≠A b := by
    refine Fin.addCases (motive:=fun b=>B.A k a≠A b) ?_ ?_ b
    · intro b;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b
    · intro b;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b
  have dg d b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j b) b
  have fm u : good (F u) := Fin.addCases (motive:=fun u=>good (F u))
    (fun d=>by simpa only [F,Fin.addCases_left] using B.dm d)
    (fun u=>by simpa only [F,Fin.addCases_right] using B.fm u) u
  have fi : Function.Injective F := fin_join_injective_disjoint _ _ B.di B.fi B.df
  let ar : Fin 2→Nat := Fin.cases ((B.k i+1)+(B.k j+1)) (fun _ : Fin 1=>B.k k+1)
  let AA : (u : Fin 2)→Fin (ar u)→CentroidBlock m := Fin.cases (motive:=fun u=>Fin (ar u)→CentroidBlock m) A (fun _=>B.A k)
  let la : Nat→(u : Fin 2)→Fin (ar u)→R := fun t=>Fin.cases (motive:=fun u=>Fin (ar u)→R)
    (H.α (R0.σ t)) (fun _=>pc.α t)
  let prep : ∀ u,PreparedBlockCrossBudget (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.S
    (AA u) (fun t=>la t u) := Fin.cases
      (motive:=fun u=>PreparedBlockCrossBudget _ _ P.o good _ K P.S (AA u) (fun t=>la t u))
      R0.head (fun _=>pc.asPrepared (fun t=>sp (ρ t)))
  have aa u : ∀ a,good (AA u a) := Fin.cases (motive:=fun u=>∀ a,good (AA u a)) H.mem (fun _=>B.am k) u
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
    · intro a
      change F u≠A a
      exact Fin.addCases (motive:=fun u=>F u≠A a)
        (fun d=>by simpa only [F,Fin.addCases_left] using dg d a)
        (fun l=>by simpa only [F,Fin.addCases_right] using H.fdis l a) u
    · intro l a
      change F u≠B.A k a
      exact Fin.addCases (motive:=fun u=>F u≠B.A k a)
        (fun d=>by simpa only [F,Fin.addCases_left] using B.da d k a)
        (fun u=>by simpa only [F,Fin.addCases_right] using B.fa u k a) u
  have laP t u : ∀ a,0≤la t u a := Fin.cases (motive:=fun u=>∀ a,0≤la t u a)
    (fun a=>le_of_lt (H.pos (R0.σ t) a)) (fun _ a=>le_of_lt (pc.ap t a)) u
  have laM t u : finSum (la t u)=1 := Fin.cases (motive:=fun u=>finSum (la t u)=1)
    (H.mass (R0.σ t)) (fun _=>pc.am t) u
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
  let wG := fun t d=>compactSiteWeight (fun _ : Fin 1=>Z (ρ t) (B.D d)) 0
  let wQ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let wT := fun t=>compactSiteWeight (fun _ : Fin 1=>T t) 0
  let wt : Nat→Fin (2+(B.b+f))→R := fun t=>Fin.addCases (Fin.cases (wQ t) (fun _ : Fin 1=>wT t))
    (Fin.addCases (wG t) (fun _ : Fin f=>1))
  have wg0 d : RealConverges (fun t=>wG t d) 0 := Lρ _ _ (B.dz d ▸ P.iw _ (B.dm d))
  have gp d : ∃ a,v (B.D d) a≠0 := by
    apply Classical.byContradiction
    intro no
    have e a : v (B.D d) a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
    let c : Fin B.b→R := fun j=>if j=d then 1 else 0
    have zero a : coordinates (fun j=>v (B.D j)) c a=0 := by
      change finSum (fun j=>c j*v (B.D j) a)=0
      have eq : (fun j=>c j*v (B.D j) a)=(fun _=>0) := by
        funext j
        by_cases q : j=d
        · subst j;rw [e a,AwgnFieldToolkit.mul_zero]
        · simp only [c,q,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have E := B.dd c zero d
    simp only [c,ite_true] at E
    grind only
  have wp t u : 0<wt t u := by
    refine Fin.addCases (motive:=fun u=>0<wt t u) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>0<wt t (Fin.castAdd (B.b+f) u))
        (by simpa only [wt,Fin.addCases_left,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>Q t) 0)
        (fun _=>by simpa only [wt,Fin.addCases_left,Fin.cases_succ] using compact_weight_positive (fun _ : Fin 1=>T t) 0) u
    · intro u
      exact Fin.addCases (motive:=fun u=>0<wt t (Fin.natAdd 2 u))
        (fun d=>by simpa only [wt,Fin.addCases_right,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>Z (ρ t) (B.D d)) 0)
        (fun _=>by simp only [wt,Fin.addCases_right];grind only) u
  have nz u : g u=0→∃ a,V u a≠0 := by
    refine Fin.addCases (motive:=fun u=>g u=0→∃ a,V u a≠0) ?_ ?_ u
    · intro u
      refine Fin.cases (motive:=fun u=>g (Fin.castAdd (B.b+f) u)=0→∃ a,V (Fin.castAdd (B.b+f) u) a≠0) ?_ ?_ u
      · intro z
        have H0 : ∃ a,R0.x a≠0 := by
          apply Classical.byContradiction
          intro no
          have E : R0.x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
          have M := R0.mass
          change R0.Ω=0 at z
          rw [z,E] at M
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at M
          grind only
        simpa only [V,Fin.addCases_left,Fin.cases_zero] using H0
      · intro b z
        simpa only [V,Fin.addCases_left,Fin.cases_succ] using physical_covering_val_nonzero_of_weight_zero p
          (by simpa only [g,Fin.addCases_left,Fin.cases_succ] using z)
    · intro u
      exact Fin.addCases (motive:=fun u=>g (Fin.natAdd 2 u)=0→∃ a,V (Fin.natAdd 2 u) a≠0)
        (fun d _=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using gp d)
        (fun _ z=>by simp only [g,Fin.addCases_right] at z;grind only) u
  have wl u : RealConverges (fun t=>wt t u) (g u) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u) (g u)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (B.b+f) u)) (g (Fin.castAdd (B.b+f) u)))
        (by simpa only [wt,g,Fin.addCases_left,Fin.cases_zero] using R0.wL)
        (fun _=>by simpa only [wt,g,Fin.addCases_left,Fin.cases_succ,wT,T,C,id] using Lρ _ _ p.weightL) u
    · intro u
      exact Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)) (g (Fin.natAdd 2 u)))
        (fun d=>by simpa only [wt,g,Fin.addCases_right,Fin.addCases_left] using wg0 d)
        (fun _=>by simpa only [wt,g,Fin.addCases_right] using limit_const (1:R)) u
  have vl u a : RealConverges (fun t=>wt t u*Pr t u a) (V u a) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u*Pr t u a) (V u a)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (B.b+f) u)*Pr t (Fin.castAdd (B.b+f) u) a) (V (Fin.castAdd (B.b+f) u) a))
        (by simpa only [wt,Pr,V,Fin.addCases_left,Fin.cases_zero] using R0.xL a)
        (fun _=>by simpa only [wt,Pr,V,Fin.addCases_left,Fin.cases_succ,wT,T,C,id] using Lρ _ _ (p.valL a)) u
    · intro u
      exact Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)*Pr t (Fin.natAdd 2 u) a) (V (Fin.natAdd 2 u) a))
        (fun d=>by simpa only [wt,Pr,V,F,Fin.addCases_right,Fin.addCases_left] using Lρ _ _ (P.iv _ (B.dm d) a))
        (fun u=>by simpa only [wt,Pr,V,F,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u a)) u
  rcases compact_normal_dimension_no_guards (d:=3) G Gi Raw Pr K wt g V vo wp nz wl vl rel with done|step
  · apply Or.inl
    let ar' : Fin 2→Nat := Fin.cases ((B.k i+1)+B.k j) (fun _ : Fin 1=>B.k k)
    have qt u : ar' u+1=ar u := Fin.cases (motive:=fun u=>ar' u+1=ar u) rfl (fun _=>rfl) u
    let I := fun u (a : Fin (ar' u+1))=>Fin.cast (qt u) a
    let AT := fun u a=>AA u (I u a)
    let LT := fun t u a=>la t u (I u a)
    have Dd d u : ∀ a,B.D d≠AA u a := Fin.cases (motive:=fun u=>∀ a,B.D d≠AA u a) (dg d) (fun _=>B.da d k) u
    have ed : HasTargetDotEdges (f+1) Raw := by
      simpa only [show 2+(B.b+f)-3=f+1 by omega] using done
    have Xeq t : (fun u=>coordinates (fun a=>Z (ρ t) (AT u a)) (LT t u))=
        Fin.cases (U t) (fun _ : Fin 1=>C t) := by
      funext u a
      have ee := cast_fin_sum (qt u) (fun b=>la t u b*Z (ρ t) (AA u b) a)
      change coordinates (fun a=>Z (ρ t) (AT u a)) (LT t u) a=_
      refine ee.trans ?_
      exact Fin.cases (motive:=fun u=>finSum (fun b=>la t u b*Z (ρ t) (AA u b) a)=
        Fin.cases (motive:=fun _=>Fin (n+7)→R) (U t) (fun _ : Fin 1=>C t) u a)
        rfl (fun _=>rfl) u
    have Feq t : (fun a=>Z (ρ t) (F a))=Fin.addCases (fun d=>Z (ρ t) (B.D d)) (fun a=>Z (ρ t) (B.F a)) := by
      funext a
      exact Fin.addCases (motive:=fun a=>Z (ρ t) (F a)=Fin.addCases
        (motive:=fun _=>Fin (n+7)→R) (fun d=>Z (ρ t) (B.D d)) (fun a=>Z (ρ t) (B.F a)) a)
        (fun d=>by simp only [F,Fin.addCases_left]) (fun l=>by simp only [F,Fin.addCases_right]) a
    refine append_guard_family_sized_witness ar' good Z B.F AT B.D (fun u a=>aa u (I u a)) B.dm
      (fun d u a=>Dd d u (I u a)) B.di (fun u v ne a b=>dd u v ne (I u a) (I v b))
      (fun u a b=>Ne.symm (by simpa only [F,Fin.addCases_right] using fa (Fin.natAdd B.b b) u (I u a))) B.df ρ rs LT
      (fun t u a=>laP t u (I u a)) (fun t u=>(cast_fin_sum (qt u) (la t u)).trans (laM t u)) ?_
    simpa only [Xeq,←Feq] using ed
  · exact Or.inr ⟨rel,step⟩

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
