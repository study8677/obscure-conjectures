import AWGNActivatedSimplexHeadRetunesGuardFamilySeven
import AWGNStableGroupWitnessFromHead
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_all_guards_family_retained_full_span {m n f h a e b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+B.b)+b=7)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (ld : ∀ i u a,B.A (I i) u≠A a) (da : ∀ d a,B.D d≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (er : ∀ i a b,dot (E a) (v (B.A (I i) b))=0)
    (eg : ∀ a d,dot (E a) (v (B.D d))=0)
    (lp : ∀ i,0<(P.cov (I i)).pk.weight) (lv : ∀ i,(P.cov (I i)).pk.val=(fun _=>0)) (yz : ∀ i,y i=(fun _=>0))
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (c : Fin B.b→R) (cp : ∀ d,0<c d)
    (opp : X.val=(fun a=> -(coordinates (fun d=>v (B.D d)) c a))) :
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z B.F ((q+1)+f)) := by
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) A B.D
  let D := fun d=>v (B.D d)
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let J := joinVectors E D
  let Q := joinVectors J T
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ ei B.dd eg
  have JiT a b : dot (J a) (T b)=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using er (pick b).1 a (pick b).2)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,D,T] using (AwgnFieldProjection.dot_comm _ _).trans (B.ed _ (pick b).2 a)) a
  have Qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ Ji ti JiT
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have wg C (m : C∈base) a : dot (P.W0 a) (v C)=0 := geom.2.1 _ m _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have JW a b : dot (P.W0 a) (J b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ew a b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right,D] using wg _ (B.dm b) a) b
  have QW a b : dot (P.W0 a) (Q b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using JW a b)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using wg _ (B.am _ (pick b).2) a) b
  let N := joinVectors P.W0 Q
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 Qi QW
  have len : n+7=n+((e+B.b)+b) := by omega
  let N' := fun a : Fin (n+7)=>N (Fin.cast len a)
  have N'i := independent_rows_cast len N Ni
  have span x (w : ∀ i,dot (P.W0 i) x=0) (ex : ∀ i,dot (E i) x=0)
      (dx : ∀ i,dot (D i) x=0) (tx : ∀ i j,dot (v (B.A (I i) j)) x=0) : x=(fun _=>0) := by
    have jn b : dot (J b) x=0 := Fin.addCases (motive:=fun b=>dot (J b) x=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ex b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using dx b) b
    have qn b : dot (Q b) x=0 := Fin.addCases (motive:=fun b=>dot (Q b) x=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using jn b)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using tx (pick b).1 (pick b).2) b
    have nn b : dot (N' b) x=0 := Fin.addCases (motive:=fun b=>dot (N b) x=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using w b)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using qn b) (Fin.cast len b)
    obtain ⟨c,ce⟩ := AwgnFieldProjection.basis_spans N' N'i x
    have pol := congrArg (dot x) ce
    rw [AwgnFieldProjection.dot_coordinates] at pol
    have z : (fun a=>c a*dot x (N' a))=(fun _=>0) := by
      funext a
      rw [AwgnFieldProjection.dot_comm x,nn a,AwgnFieldToolkit.mul_zero]
    rw [z,AwgnFieldProjection.finSum_zero] at pol
    exact funext (AwgnFieldProjection.dot_self_eq_zero x pol.symm)
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
  let Pr := fun t=>orthogonalResidual (fun j=>P.W (τ t) (X.block.p j)) (X.block.hp t) (U t)
  let qh := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  have non : ∃ a,X.val a≠0 := by
    classical
    by_cases nz : ∃ a,X.val a≠0
    · exact nz
    let h : X.val=(fun _=>0) := funext fun a=>Classical.byContradiction (fun e=>nz ⟨a,e⟩)
    have ma := X.mass
    rw [xz,h] at ma
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at ma
    grind only
  have defL d := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) (B.D d)) Pr
    (fun t=>Z (τ t) (B.D d)) qh (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B.D d)) 0) K X.val (v (B.D d))
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (xz ▸ X.limW) (limit_along_strict_steps _ _ (B.dz d ▸ P.iw _ (B.dm d)) τ ts)
    X.limV (fun j=>limit_along_strict_steps _ _ (P.iv _ (B.dm d) j) τ ts)
    (X.block.external_relative _ (B.dm d) (da d))
  let pc i := (P.cov (I i)).pk
  have bz i j : RealConverges (fun t=>orthogonalResidual (fun a=>P.W (τ t) ((pc i).p a)) ((pc i).h (τ t))
      (coordinates (fun a=>Z (τ t) (B.A (I i) a)) ((pc i).α (τ t))) j) 0 := by
    have rr := recovery_limit_when_weight_positive _ _ _ _ (lp i)
      (limit_along_strict_steps _ _ (pc i).weightL τ ts) (limit_along_strict_steps _ _ ((pc i).valL j) τ ts)
    simpa only [pc,id_eq,lv,show (0:R)/(pc i).weight=0 by grind only] using rr
  have fz i j : RealConverges (fun t=>Z (τ t) (B.F i) j) 0 := by
    simpa only [yz] using limit_along_strict_steps _ _ (yl i j) τ ts
  obtain ⟨η,es,θ,θp,θm,edges⟩ := activated_simplex_head_retunes_guard_family_seven (fun i=>B.k (I i))
    P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G K0 sp P.frame
    A ag ai E ei ew L σ ss qh (fun _=>compact_weight_positive _ _) v ω B.D B.dm da B.dz B.dd B.di eg
    X.val non c cp opp (fun i=>B.A (I i)) (fun i=>B.am (I i)) ld
    (fun i a d=>Ne.symm (B.da d (I i) a)) (fun i j h=>B.dis (I i) (I j) (fun p=>h (Ii p)))
    (fun i=>B.az (I i)) (fun i=>B.l (I i)) (fun i=>B.lp (I i)) (fun i=>B.lz (I i)) pc
    B.F B.fm fd (fun a b=>Ne.symm (B.df b a)) (fun a i=>B.fa a (I i))
    span X.global defL P.iw P.iv bz fz
  have ar : (a+B.b)+1=(a+1)+B.b := by omega
  let Ac := fun a : Fin ((a+B.b)+1)=>A' (Fin.cast ar a)
  have am a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun b=>by simpa only [A',Fin.addCases_left] using ag b)
    (fun d=>by simpa only [A',Fin.addCases_right] using B.dm d) a
  have apart U (ua : ∀ a,U≠A a) (ud : ∀ d,U≠B.D d) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',Fin.addCases_left] using ua b)
      (fun d=>by simpa only [A',Fin.addCases_right] using ud d) b
  let θc t a := θ t (Fin.cast ar a)
  have eq t : coordinates (fun a=>Z (τ (η t)) (Ac a)) (θc t)=coordinates (fun a=>Z (τ (η t)) (A' a)) (θ t) := by
    funext j
    exact finSum_cast_real ar (fun a=>θ t a*Z (τ (η t)) (A' a) j)
  have out : HasTargetDotEdges ((q+f)+1) (fun t=>Fin.cases
      (coordinates (fun a=>Z (τ (η t)) (Ac a)) (θc t))
      (Fin.addCases (fun i : Fin q=>coordinates (fun a=>Z (τ (η t)) (B.A (I i) a)) ((pc i).α (τ (η t))))
        (fun j=>Z (τ (η t)) (B.F j)))) := by simp only [eq];exact edges
  obtain ⟨W⟩ := stable_group_witness_from_head (fun i=>B.k (I i)) (fun D=>D∈base) Z B.F
    Ac (fun i=>B.A (I i)) (fun a=>am (Fin.cast ar a)) (fun i=>B.am (I i))
    (fun a i b=>Ne.symm (apart _ (ld i b) (fun d=>Ne.symm (B.da d (I i) b)) (Fin.cast ar a)))
    (fun i j ne=>B.dis (I i) (I j) (fun h=>ne (Ii h)))
    (fun a u=>Ne.symm (apart _ (fd u) (fun d=>Ne.symm (B.df d u)) (Fin.cast ar a)))
    (fun i a u=>Ne.symm (B.fa u (I i) a)) (fun t=>τ (η t)) (strict_steps_compose_sequences τ η ts es)
    θc (fun t i=>(pc i).α (τ (η t))) (fun t a=>θp t (Fin.cast ar a))
    (fun t=>(finSum_cast_real ar (θ t)).trans (θm t))
    (fun t i a=>le_of_lt ((pc i).ap (τ (η t)) a)) (fun t i=>(pc i).am (τ (η t))) out
  exact ⟨⟨W.σ,W.ss,W.arity,W.A,W.ag,W.aa,W.af,W.α,W.ap,W.am,W.edges⟩⟩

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
