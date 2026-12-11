import AWGNTenthSecondaryOldAbsorbsSpare
import AWGNTwoPreparedCompactLineTargets
import AWGNTwoMacroSubtargetWitness
import AWGNSimplexCoveringAsPrepared

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def LowTwoGuardHistory.secondOpposedFreshPair {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {B : TenthLowFamilyLabels (f:=f) base ω v h} {i j : Fin B.q} {d l : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrame (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+5)→R}
    (H : LowTwoGuardHistory B i j d l P y) : Prop :=
    ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (x : Fin (n+5)→R)
      (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesTwoSites i d l) (fun t=>H.stage.θ (σ t))),
      let ρ := fun t=>H.stage.σ (σ t)
      let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesTwoSites i d l u)) (H.stage.θ (σ t))
      let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
      (P.cov j).pk.weight=0 ∧ RealConverges w 0 ∧ (∀ l,RealConverges (fun t=>w t*pr t l) (x l)) ∧
      (∀ l,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l)) ∧
      (∃ r:R,0<r ∧ ∀ l,x l+r*(P.cov j).pk.val l=0) ∧ (∀ l,dot (P.cov j).pk.val (y l)=0)

set_option maxHeartbeats 38000000 in
theorem LowTwoGuardHistory.after_double_activation_terminal_or_opposed {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {B : TenthLowFamilyLabels (f:=f) base ω v h} (hq : B.q=2) (hb : B.b=2) (small : h≤6)
    {i j : Fin B.q} (ij : i≠j) {d l : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrame (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+5)→R}
    (H : LowTwoGuardHistory B i j d l P y) (sp : ∀ t,0<s t)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+h-5)) ∨ H.secondOpposedFreshPair := by
  classical
  let A := B.activatesTwoSites i d l
  let C := B.A j
  let E := B.activatesTwoProbes i d l
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let τ := H.stage.σ
  have ts : StrictSteps τ := H.stage.ss
  let Lt := fun (u : Nat→R) (c : R) (H : RealConverges u c)=>limit_along_strict_steps u c H τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frτ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ frτ.2.2.2.2.2.2.2.1 P.o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,D,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun u a=>Lt _ _ (P.WL u a)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) frτ A H.mem (fun _ _ h=>H.inj h) o loc oi po co oh H.stage.θ H.stage.tp H.stage.tm H.stage.rate
      E v ω H.stage.probe (fun D h=>Lt _ _ (P.iw D h)) (fun D h a=>Lt _ _ (P.iv D h a))
  let ρ := fun t=>τ (σ t)
  have rs := strict_steps_compose_sequences τ σ ts ss
  let Lρ := fun (u : Nat→R) (c : R) (H : RealConverges u c)=>limit_along_strict_steps u c H ρ rs
  let α := fun t=>H.stage.θ (σ t)
  let U := fun t=>coordinates (fun u=>Z (ρ t) (A u)) (α t)
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
  let pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (o u)) (oh (σ t)) (U t)
  have PrE : pr=pr' := funext eq
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  have wp : RealConverges w Ω := by dsimp only [w];rw [PrE];exact wL
  have xp l : RealConverges (fun t=>w t*pr t l) (x l) := by dsimp only [w];rw [PrE];exact xL l
  let pc := (p j).rebase ρ rs
  let Q := pc.asPrepared (fun t=>sp (ρ t))
  let T := fun u : Fin (B.k j)=>v (C u.succ)
  let G := joinVectors E T
  let Head := joinVectors P.W0 G
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 := geo.2.1 _ (B.am j b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j b.succ)) a
  have GW a b : dot (P.W0 a) (G b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (G b)=0)
    (fun b=>by simpa only [G,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [G,joinVectors,Fin.addCases_right] using TW a b) b
  have GI : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (B.tail_independent j)
    (fun a b=>H.pTail a b.succ)
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 GI GW
  have ort a (l : Fin (n+5)→R) (w : ∀ b,dot (P.W0 b) l=0)
      (zp : ∀ b,dot (E b) l=0) (tp : ∀ b,dot (T b) l=0) : dot (Head a) l=0 :=
    Fin.addCases (motive:=fun a=>dot (Head a) l=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using w a)
      (fun a=>Fin.addCases (motive:=fun b=>dot (Head (Fin.natAdd n b)) l=0)
        (fun b=>by simpa only [Head,G,joinVectors,Fin.addCases_left,Fin.addCases_right] using zp b)
        (fun b=>by simpa only [Head,G,joinVectors,Fin.addCases_right] using tp b) a) a
  have tX u : dot (T u) x=0 := positive_dependency_polar_is_orthogonal (fun w=>v (C w))
    (B.l j) (B.lp j) (B.lz j) x (fun w=>pol _ (B.am j w) (H.jdis w) (B.az j w)) u.succ
  have tY b u : dot (T b) (y u)=0 :=
    positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
      (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
        (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
        (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
        (P.iv _ (B.am j a)) (yl u)
        (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) b.succ
  let e := ((B.k i+1)+1)+B.k j
  have census := B.last_two_guard_census hq hb small
  have ui := census.2.2.2 i
  have uj := census.2.2.2 j
  have hc := census.1
  have co := B.two_tail_count hq i j ij
  have hsize := B.height_count
  have dim : (n+e)+1=n+5 := by dsimp [e];omega
  have key : f+1=f+h-5 := by omega
  have result := two_prepared_compact_line_targets dim Head HI (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) A C B.F (B.am j) B.fm
    H.jdis H.fdis (fun i=>B.fa i j) α pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am D Q x (p j).val y Ω (p j).weight
    (fun u=>ort u x xW xE tX)
    (fun u=>ort u _ (p j).Wval H.pJ (fun a=>(p j).Aval a.succ))
    (fun u b=>ort u _ (fun w=>geo.2.2 _ (B.fm b) _ (yl b) w) (fun e=>H.pY e b) (fun w=>tY w b))
    xM (p j).mass
    (fun t i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ρ t) _ _ (B.fm i) (B.fm j) (fun h=>ne (B.fi h)))
    wp pc.weightL xp pc.valL (fun u l=>Lρ _ _ (yl u l))
  rcases result with terminal|⟨wz,jz⟩
  · rw [key] at terminal
    exact Or.inl ⟨⟨ρ,rs,_,_,A,C,by omega,by omega,H.mem,B.am j,H.jdis,H.fdis,(fun i=>B.fa i j),α,pc.α,
      (fun t u=>le_of_lt (H.stage.tp (σ t) u)),(fun t u=>le_of_lt (pc.ap t u)),(fun t=>H.stage.tm (σ t)),pc.am,terminal⟩⟩
  · have xnz : ∃ l,x l≠0 := by
      apply Classical.byContradiction
      intro he
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>he ⟨j,h⟩))
      rw [E,wz] at xM
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
      grind only
    let V := fun t=>coordinates (fun u=>Z (ρ t) (C u)) (pc.α t)
    let Vr := fun t=>orthogonalResidual (fun i=>P.W (ρ t) (Q.p i)) (Q.hp t) (V t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Vr t) 0
    have xy : dot x (p j).val≤0 :=
      normalized_relative_pair_score_nonpositive _ pr Vr w q K 0 0 x (p j).val
        (two_prepared_blocks_relative_score _ _ P.o good _ (fun t=>sp (ρ t)) K P.S A C (B.am j) H.jdis
          α pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am D Q)
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (wz ▸ wp) (jz ▸ pc.weightL) (by rw [AwgnFieldToolkit.zero_mul]) xp pc.valL
    have no : ¬CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>(p j).val)) := by
      intro I
      have AI : CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>(p j).val)) := I
      have HN u v : dot (Head u) (Fin.cases x (fun _ : Fin 1=>(p j).val) v)=0 :=
        Fin.cases (motive:=fun v=>dot (Head u) (Fin.cases x (fun _ : Fin 1=>(p j).val) v)=0)
          (ort u x xW xE tX)
          (fun _=>ort u _ (p j).Wval H.pJ (fun a=>(p j).Aval a.succ)) v
      have II := AwgnFieldProjection.independent_orthogonal_join _ _ HI AI HN
      have bound := AwgnFieldProjection.ambient_dimension_bound _ II
      dsimp [e] at bound
      omega
    obtain ⟨r,rp,rel⟩ := dependent_nonzero_nonacute_pair_opposed x (p j).val xnz
      (physical_covering_val_nonzero_of_weight_zero (p j) jz) xy no
    have yY u : dot (p j).val (y u)=0 := by
      have xpol : dot x (y u)≤0 :=
        normalized_relative_pair_score_nonpositive _ pr (fun t=>Z (ρ t) (B.F u)) w (fun _=>1) K 0 1 x (y u)
          (D.external_relative _ (B.fm u) (H.fdis u)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
          (wz ▸ wp) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xp
          (fun l=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u l))
      have ypol : dot (p j).val (y u)≤0 :=
        normalized_relative_pair_score_nonpositive _ Vr (fun t=>Z (ρ t) (B.F u)) q (fun _=>1) K 0 1 (p j).val (y u)
          (Q.external_relative _ (B.fm u) (fun i=>B.fa u j i)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
          (jz ▸ pc.weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) pc.valL
          (fun l=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u l))
      have X : x=(fun l=>(-r)*(p j).val l) := by funext l;have H:=rel l;grind only
      rw [X,dot_scale_left_real] at xpol
      have Y' : r*(-dot (p j).val (y u))≤r*0 := by
        rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (p j).val (y u))=(-r)*dot (p j).val (y u) from by grind only]
      have T := positive_scale_le_cancel rp Y'
      grind only
    have xg l : RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l) := by
      dsimp only [w];rw [PrE];exact xG l
    exact Or.inr ⟨σ,ss,x,D,jz,wz ▸ wp,xp,xg,⟨r,rp,rel⟩,yY⟩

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
