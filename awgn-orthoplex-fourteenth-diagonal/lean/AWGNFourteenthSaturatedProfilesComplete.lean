import AWGNFourteenthSaturatedConfigurationTransition
import AWGNFourteenthVariableTailNormalFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates dot_zero_right coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

theorem saturated_probe_annihilator {l b d : Nat} (dim : l+b=d)
    (N : Fin l→Fin d→R) (G : Fin b→Fin d→R)
    (Ni : CoordinateIndependent N) (Gi : CoordinateIndependent G) (Ng : ∀ a b,dot (N a) (G b)=0)
    (x p : Fin d→R) (hx : ∀ a,dot (N a) x=0) (pg : ∀ b,dot (G b) p=0) : dot p x=0 := by
  subst d
  obtain ⟨r,e⟩ := complement_basis_spans N G Ni Gi Ng p pg
  rw [dot_comm,←e,dot_coordinates]
  have e' : (fun i=>r i*dot x (N i))=(fun _=>0) := by
    funext i
    rw [dot_comm x, hx,AwgnFieldToolkit.mul_zero]
  rw [e',AwgnFieldProjection.finSum_zero]

theorem saturated_core_annihilator {a d : Nat} (A : Fin (a+1)→Fin d→R) (c : Fin (a+1)→R)
    (cp : 0<c 0) (ce : coordinates A c=(fun _=>0)) (x : Fin d→R)
    (tail : ∀ i : Fin a,dot (A i.succ) x=0) : ∀ i,dot (A i) x=0 := by
  have e := congrArg (dot x) ce
  rw [dot_coordinates,dot_zero_right,AwgnFieldProjection.finSum_succ] at e
  have z : (fun i : Fin a=>c i.succ*dot x (A i.succ))=(fun _=>0) := by
    funext i
    rw [dot_comm x,tail,AwgnFieldToolkit.mul_zero]
  rw [z,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,dot_comm x] at e
  have cn : c 0≠0 := by grind only
  have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) cn
  have hx := congrArg (fun z:R=>z*(1/c 0)) e
  have h0 : dot (A 0) x=0 := by grind only
  exact Fin.cases (motive:=fun i=>dot (A i) x=0) h0 tail

section
variable {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
  {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
  {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
  (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)

set_option maxHeartbeats 20500000 in
theorem saturated_initial_configuration (rank : B.a+B.b=7)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (SaturatedConfiguration B P y B.b) := by
  let M := fun i=>SaturatedMacroAt.ofCover B P K0 sp i
  let T := fun j : Fin B.a=>v (B.A (B.pick j).1 (B.pick j).2)
  let N := joinVectors P.W0 T
  let G := fun d=>v (B.D d)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have normal (C : CentroidBlock m) (cg : C∈base) a : dot (P.W0 a) (v C)=0 :=
    geo.2.1 _ cg _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ cg) a
  have tw a j : dot (P.W0 a) (T j)=0 := normal _ (B.am _ _) a
  have ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 B.ei tw
  have dim : n+B.a+B.b=n+7 := by omega
  have lift x (w : ∀ a,dot (P.W0 a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using t a) a
  have ng d : ∀ a,dot (N a) (G d)=0 := lift _ (normal _ (B.dm d)) (fun j=>B.ed _ _ d)
  let geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base) B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame
    ω v B.az B.l B.lp B.lz
    B.pick id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
  have nx i : ∀ a,dot (N a) (M i).x=0 := lift _ (P.cov i).pk.Wval
    (fun a=>by simpa only [M,SaturatedMacroAt.ofCover,T,Fin.addCases_left] using geom.2.1 a (Fin.castAdd f i))
  have ny i : ∀ a,dot (N a) (y i)=0 := lift _ (fun a=>geo.2.2 _ (B.fm i) _ (yl i) a)
    (fun a=>by simpa only [T,Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q i))
  have norm x : (∀ a,dot (N a) x=0)↔((∀ a,dot (P.W0 a) x=0) ∧ ∀ i a,dot ((M i).E a) x=0) := by
    constructor
    · intro nx
      refine ⟨fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using nx (Fin.castAdd B.a a),?_⟩
      intro i a
      exact saturated_probe_annihilator dim N G ni B.dd (fun a d=>ng d a) x (v (B.A i a.succ)) nx
        (fun d=>(dot_comm _ _).trans (B.ed i a.succ d))
    · rintro ⟨w,e⟩
      exact lift _ w (fun j=>saturated_core_annihilator (fun a=>v (B.A (B.pick j).1 a)) (B.l (B.pick j).1)
        (B.lp _ 0) (B.lz _) x (e (B.pick j).1) (B.pick j).2)
  exact ⟨⟨id,(fun t=>Nat.lt_succ_self t),M,B.dis,B.fa,id,(fun _ _ e=>e),B.da,n+B.a,dim,N,ni,norm,nx,ny,ng⟩⟩

include P in
theorem FourteenthLowFamilyLabelsSevenResidual.saturated_profiles_complete (rank : B.a+B.b=7)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ a : Nat,Nonempty (DependentSizedSubtargetWitness (B.q+a) (fun D=>D∈base) Z B.F (B.q+f)) := by
  obtain ⟨S⟩ := saturated_initial_configuration B P rank K0 sp y yl
  exact S.complete B P K0 sp yl

end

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
