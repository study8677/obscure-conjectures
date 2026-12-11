import AWGNActivatedSimplexHeadRetunesGuardFamilySeven
import AWGNStableGroupWitnessFromHead
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_selected_guards_one_retained_full_span {m n f h a e b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (l : Fin B.q) (G : Fin b→Fin B.b) (Gi : Function.Injective G)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+b)+B.k l=7)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (ld : ∀ u a,B.A l u≠A a) (da : ∀ d a,B.D (G d)≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (er : ∀ a b,dot (E a) (v (B.A l b))=0)
    (eg : ∀ a d,dot (E a) (v (B.D (G d)))=0)
    (lp : 0<(P.cov l).pk.weight) (lv : (P.cov l).pk.val=(fun _=>0)) (yz : ∀ i,y i=(fun _=>0))
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (c : Fin b→R) (cp : ∀ d,0<c d)
    (opp : X.val=(fun a=> -(coordinates (fun d=>v (B.D (G d))) c a))) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun d=>B.D (G d))
  let D := fun d=>v (B.D (G d))
  let T := fun a : Fin (B.k l)=>v (B.A l a.succ)
  let J := joinVectors E D
  let Q := joinVectors J T
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ ei (independent_injective_owner_subframe _ B.dd G Gi) eg
  have JiT a b : dot (J a) (T b)=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using er a b.succ)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,D,T] using (AwgnFieldProjection.dot_comm _ _).trans (B.ed l b.succ (G a))) a
  have Qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent l) JiT
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have wg C (m : C∈base) a : dot (P.W0 a) (v C)=0 := geom.2.1 _ m _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have JW a b : dot (P.W0 a) (J b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ew a b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right,D] using wg _ (B.dm (G b)) a) b
  have QW a b : dot (P.W0 a) (Q b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using JW a b)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using wg _ (B.am l b.succ) a) b
  let N := joinVectors P.W0 Q
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 Qi QW
  have len : n+7=n+((e+b)+B.k l) := by omega
  let N' := fun a : Fin (n+7)=>N (Fin.cast len a)
  have N'i := independent_rows_cast len N Ni
  have span x (w : ∀ i,dot (P.W0 i) x=0) (ex : ∀ i,dot (E i) x=0)
      (dx : ∀ i,dot (D i) x=0) (tx : ∀ i,dot (v (B.A l i)) x=0) : x=(fun _=>0) := by
    have jn b : dot (J b) x=0 := Fin.addCases (motive:=fun b=>dot (J b) x=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ex b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using dx b) b
    have qn b : dot (Q b) x=0 := Fin.addCases (motive:=fun b=>dot (Q b) x=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using jn b)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using tx b.succ) b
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
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  have non : ∃ a,X.val a≠0 := by
    classical
    by_cases nz : ∃ a,X.val a≠0
    · exact nz
    let h : X.val=(fun _=>0) := funext fun a=>Classical.byContradiction (fun e=>nz ⟨a,e⟩)
    have ma := X.mass
    rw [xz,h] at ma
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at ma
    grind only
  have defL d := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) (B.D (G d))) Pr
    (fun t=>Z (τ t) (B.D (G d))) q (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B.D (G d))) 0) K X.val (v (B.D (G d)))
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (xz ▸ X.limW) (limit_along_strict_steps _ _ (B.dz (G d) ▸ P.iw _ (B.dm (G d))) τ ts)
    X.limV (fun j=>limit_along_strict_steps _ _ (P.iv _ (B.dm (G d)) j) τ ts)
    (X.block.external_relative _ (B.dm (G d)) (da d))
  let I : Fin 1→Fin B.q := fun _=>l
  let pc := (P.cov l).pk
  have bz j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (τ t) (pc.p i)) (pc.h (τ t))
      (coordinates (fun i=>Z (τ t) (B.A l i)) (pc.α (τ t))) j) 0 := by
    have rr := recovery_limit_when_weight_positive _ _ _ _ lp
      (limit_along_strict_steps _ _ pc.weightL τ ts) (limit_along_strict_steps _ _ (pc.valL j) τ ts)
    simpa only [pc,id_eq,lv,show (0:R)/pc.weight=0 by grind only] using rr
  have fz i j : RealConverges (fun t=>Z (τ t) (B.F i) j) 0 := by
    simpa only [yz] using limit_along_strict_steps _ _ (yl i j) τ ts
  obtain ⟨η,es,θ,θp,θm,edges⟩ := activated_simplex_head_retunes_guard_family_seven (fun i : Fin 1=>B.k (I i))
    P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G K0 sp P.frame
    A ag ai E ei ew L σ ss q (fun _=>compact_weight_positive _ _) v ω (fun d=>B.D (G d)) (fun d=>B.dm (G d)) da (fun d=>B.dz (G d))
    (independent_injective_owner_subframe _ B.dd G Gi) (fun _ _ eq=>Gi (B.di eq)) eg
    X.val non c cp opp (fun i=>B.A (I i)) (fun _=>B.am l) (fun _=>ld)
    (fun _ a d=>Ne.symm (B.da (G d) l a)) (fun i j h=>False.elim (h (Subsingleton.elim i j)))
    (fun _=>B.az l) (fun _=>B.l l) (fun _=>B.lp l) (fun _=>B.lz l) (fun _=>pc)
    B.F B.fm fd (fun a b=>Ne.symm (B.df (G b) a)) (fun a _=>B.fa a l)
    (fun x w ex dx tx=>span x w ex dx (tx 0)) X.global defL P.iw P.iv (fun _=>bz) fz
  have ar : (a+b)+1=(a+1)+b := by omega
  let Ac := fun a : Fin ((a+b)+1)=>A' (Fin.cast ar a)
  have am a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun b=>by simpa only [A',Fin.addCases_left] using ag b)
    (fun d=>by simpa only [A',Fin.addCases_right] using B.dm (G d)) a
  have apart U (ua : ∀ a,U≠A a) (ud : ∀ d,U≠B.D (G d)) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',Fin.addCases_left] using ua b)
      (fun d=>by simpa only [A',Fin.addCases_right] using ud d) b
  let θc t a := θ t (Fin.cast ar a)
  have eq t : coordinates (fun a=>Z (τ (η t)) (Ac a)) (θc t)=coordinates (fun a=>Z (τ (η t)) (A' a)) (θ t) := by
    funext j
    exact finSum_cast_real ar (fun a=>θ t a*Z (τ (η t)) (A' a) j)
  have out : HasTargetDotEdges ((1+f)+1) (fun t=>Fin.cases
      (coordinates (fun a=>Z (τ (η t)) (Ac a)) (θc t))
      (Fin.addCases (fun _ : Fin 1=>coordinates (fun a=>Z (τ (η t)) (B.A l a)) (pc.α (τ (η t))))
        (fun j=>Z (τ (η t)) (B.F j)))) := by simp only [eq];exact edges
  obtain ⟨W⟩ := stable_group_witness_from_head (fun _ : Fin 1=>B.k l) (fun D=>D∈base) Z B.F
    Ac (fun _=>B.A l) (fun a=>am (Fin.cast ar a)) (fun _=>B.am l)
    (fun a _ b=>Ne.symm (apart _ (ld b) (fun d=>Ne.symm (B.da (G d) l b)) (Fin.cast ar a)))
    (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
    (fun a u=>Ne.symm (apart _ (fd u) (fun d=>Ne.symm (B.df (G d) u)) (Fin.cast ar a)))
    (fun _ a u=>Ne.symm (B.fa u l a)) (fun t=>τ (η t)) (strict_steps_compose_sequences τ η ts es)
    θc (fun t _=>pc.α (τ (η t))) (fun t a=>θp t (Fin.cast ar a))
    (fun t=>(finSum_cast_real ar (θ t)).trans (θm t))
    (fun t _ a=>le_of_lt (pc.ap (τ (η t)) a)) (fun t _=>pc.am (τ (η t))) out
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
