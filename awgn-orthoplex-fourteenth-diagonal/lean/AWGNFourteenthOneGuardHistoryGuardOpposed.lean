import AWGNFourteenthSuccessiveGuardCross
import AWGNFourteenthSuccessiveGuardsSecondaryPlane
import AWGNFourteenthSuccessiveGuardsFullTriangle
import AWGNFourteenthSuccessiveGuardsHistoryOpposed
import AWGNFourteenthSuccessiveGuardsTwoRetainedTerminal
import AWGNFourteenthOneGuardTwoRetainedInitialLastThree

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_history_guard_opposed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (hi : B.k i=1) (hj : B.k j=1) (hk : B.k k=1)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (initial : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)))
    (xz : X.weight=0) (c : R) (cp : 0<c)
    (second : X.val=(fun a=> -(c*v (B.D l) a)))
    (gj : dot (v (B.D l)) (P.cov j).pk.val=0)
    (gk : dot (v (B.D l)) (P.cov k).pk.val=0)
    (gy : ∀ a,dot (v (B.D l)) (y a)=0) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro T U E Q qi qw qy qj qk qg
  let A0 := B.activatesOneSites i d
  let D := B.D l
  let A := appendReservedOwner A0 D
  let G := joinVectors E (fun _ : Fin 1=>v D)
  let Rq := joinVectors G (joinVectors T U)
  let ρ := fun t=>L.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let ps := P.rebase ρ rs
  let zs := fun t=>Z (ρ t)
  let Ss := fun t=>s (ρ t)
  have spp t : 0<Ss t := sp (ρ t)
  have yL a b : RealConverges (fun t=>zs t (B.F a) b) (y a b) := limit_along_strict_steps _ _ (yl a b) ρ rs
  have da a : D≠A0 a :=
    Fin.addCases (motive:=fun a=>D≠A0 a)
      (fun a=>by simpa only [D,A0,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [D,A0,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
  have gn : ∃ a,v D a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v D=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind : CoordinateIndependent (fun _ : Fin 1=>v D) :=
      independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>l) (fun _ _ _=>Subsingleton.elim _ _)
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  obtain ⟨a,an⟩ := gn
  have dp : 0<dot (v D) (v D) := by
    have non := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro no
    exact an (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have qLeft (u : Fin (B.k i+1)) : Q (Fin.castAdd (B.k j+B.k k) u)=E u := by
    simp only [Q,joinVectors,Fin.addCases_left]
  have qRight (u : Fin (B.k j+B.k k)) : Q (Fin.natAdd (B.k i+1) u)=joinVectors T U u := by
    simp only [Q,joinVectors,Fin.addCases_right]
  have eg a : dot (E a) (v D)=0 := by simpa only [qLeft] using qg (Fin.castAdd (B.k j+B.k k) a)
  obtain ⟨_,act,_⟩ := X.activateRemainingGuardOnSampledBaseSeven ss P.WL K0 sp L.mem L.inj L.pInd L.pW
    D (B.dm l) da (B.dz l) dp eg c cp xz second P.iw P.iv
  have ag a : A a∈base := Fin.addCases (motive:=fun a=>A a∈base)
    (fun a=>by simpa only [A,append_reserved_owner_left] using L.mem a)
    (fun _=>by simpa only [A,append_reserved_owner_right] using B.dm l) a
  have ai : Function.Injective A := append_reserved_owner_injective A0 D L.inj (fun a=>Ne.symm (da a))
  have ext t (td : ∀ u a,B.A t u≠A0 a) u a : B.A t u≠A a :=
    Fin.addCases (motive:=fun a=>B.A t u≠A a)
      (fun a=>by simpa only [A,append_reserved_owner_left] using td u a)
      (fun _=>by simpa only [A,append_reserved_owner_right] using Ne.symm (B.da l t u)) a
  have ja := ext j L.jdis
  have ka := ext k kd
  have fa u a : B.F u≠A a := Fin.addCases (motive:=fun a=>B.F u≠A a)
    (fun a=>by simpa only [A,append_reserved_owner_left] using L.fdis u a)
    (fun _=>by simpa only [A,append_reserved_owner_right] using Ne.symm (B.df l u)) a
  have Wg a : dot (P.W0 a) (v D)=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o
    (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame).2.1 _ (B.dm l) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm l)) a
  have extFrame W (w : ∀ a,dot W (Q a)=0) (g : dot W (v D)=0) : ∀ a,dot W (Rq a)=0 := by
    intro a
    exact Fin.addCases (motive:=fun a=>dot W (Rq a)=0)
      (fun a=>Fin.addCases (motive:=fun a=>dot W (Rq (Fin.castAdd (B.k j+B.k k) a))=0)
        (fun a=>by simpa only [Rq,G,joinVectors,Fin.addCases_left,qLeft] using w (Fin.castAdd (B.k j+B.k k) a))
        (fun _=>by simpa only [Rq,G,joinVectors,Fin.addCases_left,Fin.addCases_right] using g) a)
      (fun a=>by simpa only [Rq,joinVectors,Fin.addCases_right,qRight] using w (Fin.natAdd (B.k i+1) a)) a
  have gi : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join
    E (fun _ : Fin 1=>v D) L.pInd (one_row_independent_of_positive _ dp) (fun a _=>eg a)
  have Wg' a b : dot (P.W0 a) (G b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (G b)=0)
    (fun b=>by simpa only [G,joinVectors,Fin.addCases_left] using L.pW a b)
    (fun _=>by simpa only [G,joinVectors,Fin.addCases_right] using Wg a) b
  have yg' a b : dot (G a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (G a) (y b)=0)
    (fun a=>by simpa only [G,joinVectors,Fin.addCases_left] using L.pY a b)
    (fun _=>by simpa only [G,joinVectors,Fin.addCases_right] using gy b) a
  have raw t (it : i≠t) a u : dot (G a) (v (B.A t u))=0 := by
    refine Fin.addCases (motive:=fun a=>dot (G a) (v (B.A t u))=0) ?_
      (fun _=>by simpa only [G,D,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (B.ed t u l)) a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (G (Fin.castAdd 1 a)) (v (B.A t u))=0)
      (fun a=>by simpa only [G,E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left]
          using B.ao i t it a.succ u)
      (fun _=>by simpa only [G,E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right]
          using (dot_comm _ _).trans (B.ed t u d)) a
  have ti : CoordinateIndependent (joinVectors T U) :=
    AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent j) (B.tail_independent k)
      (fun a b=>B.ao j k jk a.succ b.succ)
  have ri : CoordinateIndependent Rq :=
    AwgnFieldProjection.independent_orthogonal_join _ _ gi ti (fun a b=>
      Fin.addCases (motive:=fun b=>dot (G a) (joinVectors T U b)=0)
        (fun b=>by simpa only [T,joinVectors,Fin.addCases_left] using raw j ij a b.succ)
        (fun b=>by simpa only [U,joinVectors,Fin.addCases_right] using raw k ik a b.succ) b)
  have rw' a := extFrame (P.W0 a) (qw a) (Wg a)
  have ry' a b : dot (Rq a) (y b)=0 := (dot_comm _ _).trans
    (extFrame (y b) (fun a=>(dot_comm _ _).trans (qy a b)) ((dot_comm _ _).trans (gy b)) a)
  have rj a : dot (Rq a) (P.cov j).pk.val=0 := (dot_comm _ _).trans
    (extFrame (P.cov j).pk.val (fun a=>(dot_comm _ _).trans (qj a)) ((dot_comm _ _).trans gj) a)
  have rk a : dot (Rq a) (P.cov k).pk.val=0 := (dot_comm _ _).trans
    (extFrame (P.cov k).pk.val (fun a=>(dot_comm _ _).trans (qk a)) ((dot_comm _ _).trans gk) a)
  have sj a : dot (G a) (P.cov j).pk.val=0 := by
    simpa only [Rq,joinVectors,Fin.addCases_left] using rj (Fin.castAdd (B.k j+B.k k) a)
  have sk a : dot (G a) (P.cov k).pk.val=0 := by
    simpa only [Rq,joinVectors,Fin.addCases_left] using rk (Fin.castAdd (B.k j+B.k k) a)
  have work : Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) zs B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base zs B.F (f+1)) ∨ OneMacroTerminalSevenResidual base zs B.F (f+1) := by
    rcases B.successive_guards_secondary_plane j k jk ps spp y yL (by omega) act ag ai ja ka fa ri rw' ry' rj rk with
      direct|⟨δ,ds,Y,plane⟩
    · exact Or.inl direct
    rcases plane with pair|⟨z,⟨a,ap,bal,ind⟩,fy⟩
    · rcases three_plane_opposed_exterior_orient pair with h|h|h
      · obtain ⟨wz,jz,r,rp,opp,co,fy⟩ := h
        exact Or.inr (B.successive_guards_history_opposed j k jk ps K0 spp y yL (by omega) act ag ai ja ka fa
          gi Wg' yg' (raw j ij) (raw k ik) δ ds Y wz jz r rp opp (co 2 (by decide) (by decide)).2 (fun a=>(fy a).2) sj sk)
      · obtain ⟨wz,kz,r,rp,opp,co,fy⟩ := h
        exact Or.inr (B.successive_guards_history_opposed k j (Ne.symm jk) ps K0 spp y yL (by omega) act ag ai ka ja fa
          gi Wg' yg' (raw k ik) (raw j ij) δ ds Y wz kz r rp opp (co 1 (by decide) (by decide)).2 (fun a=>(fy a).2) sk sj)
      · obtain ⟨jz,kz,r',rp',opp,_,_⟩ := h
        refine Or.inr (B.successive_guards_two_retained_terminal j k jk ps K0 spp y yL (by omega) act ag ai ja ka fa
          gi Wg' yg' (raw j ij) (raw k ik) δ ds Y ?_ jz kz r' rp' opp sk)
        intro ar e C E' R0 η es Y' sep
        have aj u b : B.A i u≠C b := fun h=>sep (Fin.castAdd 1 (Fin.castAdd 1 u)) b (by
          simpa only [A,A0,append_reserved_owner_left,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using h)
        have ad b : B.D d≠C b := fun h=>sep (Fin.castAdd 1 (Fin.natAdd (B.k i+1) (0:Fin 1))) b (by
          simpa only [A,A0,append_reserved_owner_left,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using h)
        have al b : B.D l≠C b := fun h=>sep (Fin.natAdd ((B.k i+1)+1) (0:Fin 1)) b (by
          simpa only [A,D,append_reserved_owner_right] using h)
        exact B.successive_guard_cross i j d l P sp L σ ss X iz r rp initial xz c cp second R0 η es Y' aj ad al
    · exact Or.inr (Or.inr (B.successive_guards_full_triangle j k jk ps K0 spp y yL (by omega) hj hk act
        ag ai ja ka fa δ ds Y (z 0) (z 1) (z 2) a ap bal ind (fy 1) (fy 2) ri rw' ry' rj rk))
  cases work with
  | inl w =>
    obtain ⟨w⟩ := w
    exact Or.inl ⟨w.unbase rs⟩
  | inr q =>
    cases q with
    | inl w =>
      obtain ⟨w⟩ := w
      exact Or.inr (Or.inl ⟨w.unbase ρ rs⟩)
    | inr w => exact Or.inr (Or.inr (w.unbase rs))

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
