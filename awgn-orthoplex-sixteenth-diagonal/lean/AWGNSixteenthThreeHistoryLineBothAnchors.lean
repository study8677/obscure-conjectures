import AWGNSixteenthTwoHistoryPlaneSwap
import AWGNSampledSubtargetWitnessUnbase
import AWGNSixteenthThreeHistoryLineRoles
import AWGNSixteenthExactPlanePairNormalize
import AWGNAlignedHistoricalOpposedSampledStageEight
import AWGNSixteenthTwoHistoriesRetainedFamilyNormalFullSpan
import AWGNSampledHistoricalCompactUnbaseEight

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}

theorem D16ThreeHistoryResidualLinePacket.history_cross
    (J : D16ThreeHistoryResidualLinePacket P y C D₀) (i j : Fin 3) (ne : i≠j) :
    ∀ a,dot (J.E i a) (J.X j).val=0 := by
  let L := J.L j
  let X := J.X j
  let τ t := L.σ (J.σ t)
  let tr : PhysicalCompactTrace P.frame (J.A j) (J.E j) P.W0 ω v τ (fun t=>L.θ (J.σ t)) X.weight X.val :=
    ⟨X.block,X.limW,X.limV,X.global,X.mass,X.orthW,X.orthE,X.polar⟩
  exact J.cross i (strict_steps_compose_sequences L.σ J.σ L.ss J.ss)
    (fun t a=>AwgnFieldToolkit.le_of_lt (L.tp (J.σ t) a)) (fun t=>L.tm (J.σ t)) tr (J.sep i j ne)

set_option maxHeartbeats 29000000 in
theorem D16ThreeHistoryResidualLinePacket.finish_both_histories_eight
    (J : D16ThreeHistoryResidualLinePacket P y C D₀)
    (sp : ∀ t,0<s t) (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (β : R) (bp : 0<β) (iz : (J.X i).weight=0) (jz : (J.X j).weight=0)
    (opp : (J.X i).val=(fun a=> -(β*(J.X j).val a)))
    (oc : ∀ a,dot (J.X j).val (P.cov (C a)).pk.val=0)
    (oy : ∀ a,dot (J.X j).val (y a)=0) (ok : dot (J.X j).val (J.X k).val=0) :
    Nonempty (DependentSizedSubtargetWitness ((q+1)+1) (fun D=>D∈base) Z B.F (((q+1)+1)+f)) := by
  let L := J.L i
  let L' := J.L j
  let X := J.X i
  let Y := J.X j
  let τ t := L.σ (J.σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ J.σ L.ss J.ss
  let Q := P.rebase τ ts
  let U := L'.withExactScheduleSix L.σ (J.time i j)
  have off : U=L' := ActivatedSimplexGuards.withExactScheduleSix_eq_self L' L.σ (J.time i j)
  let Y₀ : HistoricalCompactOn U P.W0 ω v J.σ := off.symm ▸ Y
  have props (S : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (J.A j) (J.E j)) (e : S=L') :
      ((e.symm ▸ Y) : HistoricalCompactOn S P.W0 ω v J.σ).val=Y.val ∧
      ((e.symm ▸ Y) : HistoricalCompactOn S P.W0 ω v J.σ).weight=Y.weight := by
    subst S
    exact ⟨rfl,rfl⟩
  have yv : Y₀.val=Y.val := (props U off).1
  have yw : Y₀.weight=Y.weight := (props U off).2
  have nonzero (a : Fin (n+8)→R) (z : (0:R)+coordSize a=1) : ∃ t,a t≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : a=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    rw [eq] at z
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at z
    grind only
  have xn := nonzero _ (iz ▸ X.mass)
  have yn := nonzero _ (jz ▸ Y.mass)
  have pp : 0<dot Y.val Y.val := by
    obtain ⟨a,e⟩ := yn
    have h:=AwgnFieldProjection.dot_self_nonneg Y.val
    apply Classical.byContradiction
    intro no
    exact e (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  let E : Fin ((J.er i+J.er j)+1)→Fin (n+8)→R := Fin.cases Y.val (joinVectors (J.E i) (J.E j))
  have vi : CoordinateIndependent E := independent_orthogonal_cons _ _ pp
    (AwgnFieldProjection.independent_orthogonal_join _ _ (J.ei i) (J.ei j) (J.ee i j ij))
    (fun a=>Fin.addCases (motive:=fun a=>dot Y.val (joinVectors (J.E i) (J.E j) a)=0)
      (fun a=>by simpa only [joinVectors,Fin.addCases_left,dot_comm] using J.history_cross i j ij a)
      (fun a=>by simpa only [joinVectors,Fin.addCases_right,dot_comm] using Y.orthE a) a)
  have rel := two_prepared_blocks_relative_score (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o
    (fun D=>D∈base) (fun t=>s (τ t)) (fun t=>sp (τ t)) K P.S (J.A i) (J.A j) (J.ag j)
    (fun a b=>Ne.symm (J.sep i j ij b a)) (fun t=>L.θ (J.σ t)) (fun t=>U.θ (J.σ t))
    (fun t a=>AwgnFieldToolkit.le_of_lt (U.tp (J.σ t) a)) (fun t=>U.tm (J.σ t)) X.block Y₀.block
  obtain ⟨_,L₀,_⟩ := aligned_historical_heads_opposed_sampled_stage_eight L L' (J.time i j) J.σ J.ss X Y₀
    0 (J.ag i) (J.ag j) (J.ai i) (J.ai j) (J.sep i j ij) sp β bp iz (yw.symm ▸ jz)
    (by simpa only [yv] using opp) xn (by simpa only [yv] using yn) (by simpa only [yv] using vi) rel
  let M : Fin ((J.ar i+1)+(J.ar j+1))→CentroidBlock m := Fin.addCases (J.A i) (J.A j)
  let ar := ((J.ar i+1)+(J.ar j+1))-1
  have eq : ((J.ar i+1)+(J.ar j+1))=ar+1 := by dsimp [ar];omega
  let M₁ (a : Fin (ar+1)) := M (Fin.cast eq.symm a)
  have act : ActivatedSimplexGuards Q.W (fun t=>Z (τ t)) P.o (fun D=>D∈base) (fun t=>s (τ t))
      K P.H P.Q P.S P.G Q.frame M₁ E := by
    let E' (a : Fin ((J.er i+J.er j)+1)) : Fin (n+8)→R :=
      Fin.cases Y₀.val (joinVectors (J.E i) (J.E j)) a
    have act₀ : ActivatedSimplexGuards Q.W (fun t=>Z (τ t)) P.o (fun D=>D∈base) (fun t=>s (τ t))
        K P.H P.Q P.S P.G Q.frame M₁ E' := L₀.castSites eq
    have e : E'=E := by dsimp only [E',E];rw [yv]
    exact e ▸ act₀
  have mg a : M a∈base := Fin.addCases (motive:=fun i=>M i∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using J.ag i a)
    (fun a=>by simpa only [M,Fin.addCases_right] using J.ag j a) a
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ (J.ai i) (J.ai j) (J.sep i j ij)
  have split {u : CentroidBlock m} (ai : ∀ a,u≠J.A i a) (aj : ∀ a,u≠J.A j a) b : u≠M₁ b :=
    Fin.addCases (motive:=fun b=>u≠M b)
      (fun b=>by simpa only [M,Fin.addCases_left] using ai b)
      (fun b=>by simpa only [M,Fin.addCases_right] using aj b) (Fin.cast eq.symm b)
  obtain ⟨δ,ds,⟨H⟩⟩ := act.compactOn_some Q.WL (fun _=>mg _)
    (fun _ _ e=>Fin.ext (congrArg Fin.val (mi e))) (fun t=>sp (τ t)) ω v Q.iw Q.iv
  have py : dot Y.val H.val=0 := H.orthE 0
  have ei a : dot (J.E i a) H.val=0 := by
    simpa only [E,Fin.cases_succ,joinVectors,Fin.addCases_left] using H.orthE (Fin.castAdd (J.er j) a).succ
  have ej a : dot (J.E j a) H.val=0 := by
    simpa only [E,Fin.cases_succ,joinVectors,Fin.addCases_right] using H.orthE (Fin.natAdd (J.er i) a).succ
  let H₀ := HistoricalCompactOn.unbaseSampledFrameEight (fr:=P.frame) τ ts act H
  let trace : PhysicalCompactTrace P.frame M₁ E P.W0 ω v (fun t=>τ (act.σ (δ t)))
      (fun t=>act.θ (δ t)) H.weight H.val :=
    ⟨H₀.block,H₀.limW,H₀.limV,H₀.global,H₀.mass,H₀.orthW,H₀.orthE,H₀.polar⟩
  have ds₀ := strict_steps_compose_sequences τ _ ts (strict_steps_compose_sequences act.σ δ act.ss ds)
  have ek := J.cross k ds₀ (fun t a=>AwgnFieldToolkit.le_of_lt (act.tp (δ t) a)) (fun t=>act.tm (δ t))
    trace (fun a=>split (J.sep k i ik.symm a) (J.sep k j jk.symm a))
  have et l (a : Fin (B.k l)) : dot (v (B.A l a.succ)) H.val=0 := by
    rcases J.protect l with apart|old
    · exact H.orthogonalPositiveCore _ (B.am _) (B.az _) (fun a=>split (apart a i) (apart a j))
        (B.l _) (B.lp _) (B.lz _) a.succ
    · obtain ⟨r,u,e⟩ := old a
      have cases : r=i∨r=j∨r=k := (by decide : ∀ i j k : Fin 3,i≠j→i≠k→j≠k→∀ r,r=i∨r=j∨r=k) i j k ij ik jk r
      rcases cases with rfl|rfl|rfl
      · exact e ▸ ei u
      · exact e ▸ ej u
      · exact e ▸ ek u
  have nn : ∀ a,dot (J.N a) H.val=0 :=
    J.absorb _ H.orthW (fun r u=>by
      rcases (by decide : ∀ i j k : Fin 3,i≠j→i≠k→j≠k→∀ r,r=i∨r=j∨r=k) i j k ij ik jk r with rfl|rfl|rfl
      · exact ei u
      · exact ej u
      · exact ek u) et
  let N : Fin ((n+7)+1)→Fin (n+8)→R := Fin.cases Y.val J.N
  have ni : CoordinateIndependent N := independent_orthogonal_cons _ _ pp J.NI
    (fun i=>(dot_comm _ _).trans (J.nX j i))
  have l : n+8=(n+7)+1 := by omega
  let Nh (i : Fin (n+8)) := N (Fin.cast l i)
  have lift x (p : dot Y.val x=0) (n : ∀ a,dot (J.N a) x=0) i : dot (Nh i) x=0 :=
    Fin.cases (motive:=fun i=>dot (N i) x=0) p n (Fin.cast l i)
  let Lk := (J.L k).withExactScheduleSix L.σ (J.time i k)
  have ke : Lk=J.L k := ActivatedSimplexGuards.withExactScheduleSix_eq_self (J.L k) L.σ (J.time i k)
  let Xk : HistoricalCompactOn Lk P.W0 ω v J.σ := ke.symm ▸ J.X k
  have kv : Xk.val=(J.X k).val := by
    have aux (S : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame (J.A k) (J.E k))
        (e : S=J.L k) : ((e.symm ▸ J.X k) : HistoricalCompactOn S P.W0 ω v J.σ).val=(J.X k).val := by
      subst S
      rfl
    exact aux Lk ke
  let K₀ := Lk.exactSample J.σ J.ss
  let K₁ := K₀.alongSixResidual act.σ act.ss
  have tm t : K₁.σ t=act.σ t := rfl
  let Xt := (Xk.exactSample J.ss).along (fun t=>act.σ (δ t)) (strict_steps_compose_sequences act.σ δ act.ss ds)
  let X₁ : HistoricalCompactOn (K₁.withExactScheduleSix act.σ tm) P.W0 ω v δ :=
    ⟨Xt.weight,Xt.val,Xt.block,Xt.limW,Xt.limV,Xt.global,Xt.mass,Xt.orthW,Xt.orthE,Xt.polar⟩
  obtain ⟨w⟩ := B.two_histories_retained_family_given_normal_full_span_eight Q (fun t=>sp (τ t)) y
    (fun a b=>limit_along_strict_steps _ _ (yl a b) τ ts)
    act K₁ tm (fun _=>mg _) (J.ag k) (fun a b=>Ne.symm
      (split (J.sep k i ik.symm b) (J.sep k j jk.symm b) a)) (fun a=>J.fa a k)
    (fun a=>split (J.fa a i) (J.fa a j)) δ ds H X₁ C J.Ci
    (fun a u=>split (J.ca a i u) (J.ca a j u)) (fun a=>J.ca a k)
    Nh (independent_rows_cast l N ni) (lift _ py nn)
    (by change ∀ a,dot (Nh a) Xk.val=0;rw [kv];exact lift _ ok (J.nX k))
    (fun a=>lift _ (oc a) (J.nC a)) (fun a=>lift _ (oy a) (J.nY a))
  exact ⟨w.unbaseSampled τ ts⟩

theorem D16ThreeHistoryResidualLinePacket.exact_if_two_histories_eight
    (J : D16ThreeHistoryResidualLinePacket P y C D₀)
    (sp : ∀ t,0<s t) (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (i j : Fin 3) (ne : i≠j)
    (hi : ∃ a,J.pair.I a=d16ThreeHistoryLabel q (d+f) i)
    (hj : ∃ a,J.pair.I a=d16ThreeHistoryLabel q (d+f) j) :
    ∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F ((q+d+2)+f)) := by
  let x (i : Fin 3) := d16ThreeHistoryLabel q (d+f) i
  let c (i : Fin q) : Fin ((((q+1)+1)+1)+(d+f)) := Fin.castAdd (d+f) i.succ.succ.succ
  let r (i : Fin d) : Fin ((((q+1)+1)+1)+(d+f)) := Fin.natAdd (((q+1)+1)+1) (Fin.castAdd f i)
  let t (i : Fin f) : Fin ((((q+1)+1)+1)+(d+f)) := Fin.natAdd (((q+1)+1)+1) (Fin.natAdd d i)
  let V : Fin ((((q+1)+1)+1)+(d+f))→Fin (n+8)→R :=
    Fin.addCases (Fin.cases (J.X 0).val (Fin.cases (J.X 1).val (Fin.cases (J.X 2).val
      (fun i=>(P.cov (C i)).pk.val)))) (Fin.addCases (fun i=>v (B.D (D₀ i))) y)
  let g : Fin ((((q+1)+1)+1)+(d+f))→R :=
    Fin.addCases (Fin.cases (J.X 0).weight (Fin.cases (J.X 1).weight (Fin.cases (J.X 2).weight
      (fun i=>(P.cov (C i)).pk.weight)))) (Fin.addCases (fun _ : Fin d=>(0:R)) (fun _ : Fin f=>1))
  let pair : ExactPlanePairCircuit V g := J.pair
  have vx i : V (x i)=(J.X i).val := by
    rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;>
      first | exact Fin.addCases_left _ | rfl
  have gx i : g (x i)=(J.X i).weight := by
    rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;>
      first | exact Fin.addCases_left _ | rfl
  have ij : x i≠x j := fun e=>ne (d16ThreeHistoryLabel_inj q (d+f) e)
  obtain ⟨β,bp,iz,jz,opp,ort⟩ := pair.specified_pair_normalizes_eight (x i) (x j) ij hi hj
  have co a : dot (J.X j).val (P.cov (C a)).pk.val=0 := by
    have off k : c a≠x k := by
      intro e
      have h:=congrArg Fin.val e
      change a.val+1+1+1=k.val at h
      have h₀:=k.isLt
      omega
    simpa only [vx,c,V,Fin.addCases_left,Fin.cases_succ] using ort _ (off i) (off j)
  have fy a : dot (J.X j).val (y a)=0 := by
    have off k : t a≠x k := by
      intro e
      have h:=congrArg Fin.val e
      change q+1+1+1+(d+a.val)=k.val at h
      have h₀:=k.isLt
      omega
    simpa only [vx,t,V,Fin.addCases_right] using ort _ (off i) (off j)
  have d0 : d=0 := by
    by_cases e : d=0
    · exact e
    let a : Fin d := ⟨0,by omega⟩
    obtain ⟨b,eb⟩ := J.raw_hit a
    obtain ⟨u,eu⟩ := hi
    obtain ⟨w,ew⟩ := hj
    have ne' : u≠w := fun h=>ij (eu.symm.trans ((congrArg J.pair.I h).trans ew))
    have off k : r a≠x k := by
      intro e
      have h:=congrArg Fin.val e
      change q+1+1+1+a.val=k.val at h
      have h₀:=k.isLt
      omega
    rcases (by decide : ∀ u w : Fin 2,u≠w→∀ b,b=u∨b=w) u w ne' b with h|h
    · exact (off i (eb.symm.trans ((congrArg J.pair.I h).trans eu))).elim
    · exact (off j (eb.symm.trans ((congrArg J.pair.I h).trans ew))).elim
  obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : Fin 3,i≠j→∃ k,k≠i∧k≠j) i j ne
  have ok : dot (J.X j).val (J.X k).val=0 := by
    simpa only [vx] using ort (x k) (fun e=>ki (d16ThreeHistoryLabel_inj q (d+f) e))
      (fun e=>kj (d16ThreeHistoryLabel_inj q (d+f) e))
  have h := J.finish_both_histories_eight sp yl i j k ne ki.symm kj.symm β bp
    (by simpa only [gx] using iz) (by simpa only [gx] using jz) (by simpa only [vx] using opp) co fy ok
  have e : ((q+1)+1)+f=(q+d+2)+f := by omega
  exact ⟨_,e ▸ h⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
