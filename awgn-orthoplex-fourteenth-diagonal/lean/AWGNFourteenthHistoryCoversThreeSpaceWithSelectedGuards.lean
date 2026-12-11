import AWGNFourteenthHistoryTwoCoversRankSixLine
import AWGNPreparedFamilyPrependThreeSpaceWithGuardFamily

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_covers_three_space_with_selected_guards {m n f h a e b q c : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (sz : e+b=4)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (cd : ∀ i u l,B.A (I i) u≠A l)
    (fd : ∀ u l,B.F u≠A l) (G : Fin c→Fin B.b) (Gi : Function.Injective G)
    (da : ∀ d l,B.D (G d)≠A l) :
    let T := fun u=>v (B.A (I (pick u).1) (pick u).2)
    let Q := joinVectors E T
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ i u,dot (Q u) (P.cov (I i)).pk.val=0) →
    (∀ u d,dot (Q u) (v (B.D (G d)))=0) →
    Nonempty (DependentSizedSubtargetWitness ((q+1)+c) (fun D=>D∈base) Z B.F ((q+1)+(c+f)-3)) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L P.W0 ω v σ,
      let p := (Fin.cases X.val (fun i=>(P.cov (I i)).pk.val) : Fin (q+1)→Fin (n+7)→R)
      let g := (Fin.cases X.weight (fun i=>(P.cov (I i)).pk.weight) : Fin (q+1)→R)
      let V : Fin ((q+1)+(c+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D (G d))) y)
      let wgt : Fin ((q+1)+(c+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin c=>(0:R)) (fun _ : Fin f=>1))
      ∃ (a : Nat) (J : Fin (a+1)→Fin ((q+1)+(c+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤3 ∧ Function.Injective J ∧ (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
        (a=3→∀ j,(∀ i,J i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
  intro T Q qi qw qy qc qd
  obtain ⟨σ,ss,⟨X⟩⟩ := L.compactOn_some P.WL ag ai sp ω v P.iw P.iv
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let pc := fun i=>(P.cov (I i)).pk.rebase τ ts
  let Kp := fun i=>(pc i).asPrepared (fun t=>sp (τ t))
  let M := joinVectors P.W0 Q
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have Mi : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 qi qw
  have len : n+4=n+(e+b) := by omega
  let N := fun a : Fin (n+4)=>M (Fin.cast len a)
  have Ni : CoordinateIndependent N := independent_rows_cast len M Mi
  have norm x (wx : ∀ a,dot (P.W0 a) x=0) (qx : ∀ a,dot (Q a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (M a) x=0)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_left] using wx a)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right] using qx a) (Fin.cast len a)
  have ct u : dot (T u) X.val=0 :=
    X.orthogonalPositiveCore (B.A (I (pick u).1)) (B.am _) (B.az _) (cd (pick u).1)
      (B.l _) (B.lp _) (B.lz _) (pick u).2
  have xq u : dot (Q u) X.val=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) X.val=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using X.orthE a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using ct a) u
  let F : Fin (c+f)→CentroidBlock m := Fin.addCases (fun d=>B.D (G d)) B.F
  have fg j : F j∈base := Fin.addCases (motive:=fun j=>F j∈base)
    (fun a=>by simpa only [F,Fin.addCases_left] using B.dm (G a))
    (fun a=>by simpa only [F,Fin.addCases_right] using B.fm a) j
  have fi : Function.Injective F := fin_join_injective_disjoint _ _ (fun _ _ eq=>Gi (B.di eq)) B.fi (fun d a=>B.df (G d) a)
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  have la : ∀ D∈base,∀ j,RealConverges
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0*Z (τ t) D j) (v D j) :=
    fun D hb j=>limit_along_strict_steps _ _ (P.iv D hb j) τ ts
  have dw d : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B.D (G d))) 0) 0 :=
    limit_along_strict_steps _ _ (B.dz (G d) ▸ P.iw (B.D (G d)) (B.dm (G d))) τ ts
  have dn d : ∃ j,v (B.D (G d)) j≠0 := by
    classical
    by_cases nz : ∃ j,v (B.D (G d)) j≠0
    · exact nz
    have h j : v (B.D (G d)) j=0 := Classical.byContradiction (fun hj=>nz ⟨j,hj⟩)
    let w : Fin B.b→R := fun u=>if u=G d then 1 else 0
    have zz j : coordinates (fun a=>v (B.D a)) w j=0 := by
      change AwgnFieldProjection.finSum (fun a=>w a*v (B.D a) j)=0
      have ea : (fun a=>w a*v (B.D a) j)=(fun _=>0) := by
        funext a
        by_cases ha : a=G d
        · subst a;rw [h,AwgnFieldToolkit.mul_zero]
        · simp only [w,ha,ite_false,AwgnFieldToolkit.zero_mul]
      rw [ea,AwgnFieldProjection.finSum_zero]
    have zero := B.dd w zz (G d)
    simp only [w,ite_true] at zero
    grind only
  have wd d i : dot (P.W0 i) (v (B.D (G d)))=0 := geom.2.1 _ (B.dm (G d)) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (G d))) i
  have xn (wz : X.weight=0) : ∃ j,X.val j≠0 := by
    classical
    by_cases nz : ∃ j,X.val j≠0
    · exact nz
    have h j : X.val j=0 := Classical.byContradiction (fun hj=>nz ⟨j,hj⟩)
    have eq : X.val=(fun _=>0) := funext h
    have ma := X.mass
    rw [wz,eq] at ma
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at ma
    grind only
  rcases prepared_family_prepend_three_space_with_guard_family (fun i=>B.k (I i)) P.W Z P.o (fun D=>D∈base) s K P.S τ ts
    (fun t=>sp (τ t)) A ag (fun i=>B.A (I i)) (fun i=>B.am (I i))
    (fun i u j=>Ne.symm (cd i j u)) (fun i j ne=>B.dis (I i) (I j) (fun h=>ne (Ii h)))
    (fun t=>L.θ (σ t)) (fun t i=>(pc i).α t)
    (fun t u=>le_of_lt (L.tp _ u)) (fun t=>L.tm (σ t))
    (fun t i u=>le_of_lt ((pc i).ap t u)) (fun t i=>(pc i).am t) X.block Kp
    B.F B.fm fd (fun a j=>B.fa a (I j)) (fun d=>B.D (G d)) (fun d=>B.dm (G d)) (fun _ _ eq=>Gi (B.di eq)) da (fun d a=>B.da (G d) (I a)) (fun d a=>B.df (G d) a) cap X.val X.weight xn
    (fun i=>(pc i).val) (fun i=>(pc i).weight)
    (fun i=>physical_covering_val_nonzero_of_weight_zero (pc i))
    y (fun i j=>limit_along_strict_steps _ _ (yl i j) τ ts) (fun d=>v (B.D (G d))) dn dw (fun d=>la (B.D (G d)) (B.dm (G d))) N Ni (norm _ X.orthW xq)
    (fun i=>norm _ (pc i).Wval (qc i))
    (fun i=>norm _ (fun t=>geom.2.2 _ (B.fm i) _ (yl i) t) (fun u=>qy u i))
    (fun d=>norm _ (wd d) (fun a=>qd a d)) X.limW X.limV (fun i=>(pc i).weightL) (fun i=>(pc i).valL) with done|extra
  · exact Or.inl done
  · exact Or.inr ⟨σ,ss,X,extra⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
