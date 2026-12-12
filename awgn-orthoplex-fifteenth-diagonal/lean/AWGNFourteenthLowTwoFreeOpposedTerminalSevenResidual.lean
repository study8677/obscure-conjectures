import AWGNFourteenthLowPureActiveSupportSevenResidual
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNDualCenteredPhysicalSimplexOpposedRecycledSevenResidual
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 34000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_free_opposed_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=0) (small : h≤8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F (f+h-7) := by
  classical
  obtain ⟨a,I,c,⟨a2,aq⟩,Ii,Iw,cp,cz⟩ := B.pure_low_active_support hb P dep
  have ae : a=2 := by omega
  subst a
  let i := I 0
  let j := I 1
  have ij : i≠j := fun x=> (by decide : (0:Fin 2)≠1) (Ii x)
  let A := B.A i
  let C := B.A j
  let pk := fun u=>(P.cov u).pk
  have iz : (pk i).weight=0 := Iw 0
  have jz : (pk j).weight=0 := Iw 1
  let U : Fin ((B.k i+1)+(B.k j+1))→CentroidBlock m := Fin.addCases A C
  have Ui : Function.Injective U := by
    intro r u eq
    revert eq
    refine Fin.addCases (motive:=fun r=>U r=U u→r=u) ?_ ?_ r
    · intro r
      refine Fin.addCases (motive:=fun u=>U (Fin.castAdd (B.k j+1) r)=U u→Fin.castAdd (B.k j+1) r=u) ?_ ?_ u
      · intro u eq
        exact congrArg _ (B.ai i (by simpa only [U,Fin.addCases_left] using eq))
      · intro u eq
        exact False.elim (B.dis i j ij r u (by simpa only [U,Fin.addCases_left,Fin.addCases_right] using eq))
    · intro r
      refine Fin.addCases (motive:=fun u=>U (Fin.natAdd (B.k i+1) r)=U u→Fin.natAdd (B.k i+1) r=u) ?_ ?_ u
      · intro u eq
        exact False.elim (B.dis j i (Ne.symm ij) r u (by simpa only [U,Fin.addCases_left,Fin.addCases_right] using eq))
      · intro u eq
        exact congrArg _ (B.ai j (by simpa only [U,Fin.addCases_right] using eq))
  have Um u : U u∈base := Fin.addCases (motive:=fun u=>U u∈base)
    (fun u=>by simpa only [U,Fin.addCases_left] using B.am i u)
    (fun u=>by simpa only [U,Fin.addCases_right] using B.am j u) u
  have Fd k u : B.F k≠U u := Fin.addCases (motive:=fun u=>B.F k≠U u)
    (fun u=>by simpa only [U,Fin.addCases_left] using B.fa k i u)
    (fun u=>by simpa only [U,Fin.addCases_right] using B.fa k j u) u
  let e := B.k i+B.k j
  let S : Fin e→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (A u.succ))
    (fun u : Fin (B.k j)=>v (C u.succ))
  let E : Fin (e+1)→Fin (n+7)→R := Fin.cases (pk j).val S
  let pick : Fin e→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  have pickE u : v (B.A (pick u).1 (pick u).2)=S u := by
    refine Fin.addCases (motive:=fun u=>v (B.A (pick u).1 (pick u).2)=S u) ?_ ?_ u
    · intro u
      rw [show pick (Fin.castAdd (B.k j) u)=⟨i,u.succ⟩ from Fin.addCases_left u]
      simp only [S,joinVectors,Fin.addCases_left,A]
    · intro u
      rw [show pick (Fin.natAdd (B.k i) u)=⟨j,u.succ⟩ from Fin.addCases_right u]
      simp only [S,joinVectors,Fin.addCases_right,C]
  have Si : CoordinateIndependent S := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) (B.tail_independent j) (fun a b=>B.ao i j ij a.succ b.succ)
  let good := fun D=>D∈base
  obtain ⟨wGeom,eGeom,_,_⟩ := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) pk y yl P.iw P.iv
  have Wtail u a : dot (P.W0 u) (S a)=0 := by
    rw [←pickE a]
    have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
    exact geom.2.1 _ (B.am (pick a).1 (pick a).2) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (pick a).1 (pick a).2)) u
  have mtail a : dot (pk j).val (S a)=0 := by
    rw [dot_comm,←pickE a]
    simpa only [Fin.addCases_left] using eGeom a (Fin.castAdd f j)
  have ytail a k : dot (S a) (y k)=0 := by
    rw [←pickE a]
    simpa only [Fin.addCases_right] using eGeom a (Fin.natAdd B.q k)
  have mpos : 0<dot (pk j).val (pk j).val := by
    obtain ⟨a,nz⟩ := physical_covering_val_nonzero_of_weight_zero (pk j) jz
    have H := AwgnFieldProjection.dot_self_nonneg (pk j).val
    apply Classical.byContradiction
    intro F
    exact nz (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have EI : CoordinateIndependent E := independent_orthogonal_cons (pk j).val S mpos Si mtail
  have EW u g : dot (P.W0 u) (E g)=0 :=
    Fin.cases (motive:=fun g=>dot (P.W0 u) (E g)=0) ((pk j).Wval u) (Wtail u) g
  obtain ⟨r,rp,opp⟩ := positive_two_support_opposed_ratio (fun u=>(pk (I u)).val) c cp cz
  have opp' a : (pk i).val a+r*(pk j).val a=0 := opp a
  have my (l : Fin B.q) (wz : (pk l).weight=0) (k : Fin f) : dot (pk l).val (y k)≤0 := by
    let raw := fun t=>coordinates (fun q=>Z t (B.A l q)) ((pk l).α t)
    let pr := fun t=>orthogonalResidual (fun q=>P.W t ((pk l).p q)) ((pk l).h t) (raw t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
    exact normalized_relative_pair_score_nonpositive _ pr (fun t=>Z t (B.F k)) w (fun _=>1) K 0 1
      (pk l).val (y k) (covering_simplex_external_relative (pk l) _ (B.fm k) (B.fa k l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (by simpa only [wz,id] using (pk l).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (pk l).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl k a)
  have rayY k : dot (pk j).val (y k)=0 := by
    have EA : (pk i).val=(fun a=>(-r)*(pk j).val a) := by funext a;have J:=opp' a;grind only
    have m := my i iz k
    rw [EA,dot_scale_left_real] at m
    have q := my j jz k
    have eq : r*(-dot (pk j).val (y k))=(-r)*dot (pk j).val (y k) := by grind only
    have mm : r*(-dot (pk j).val (y k))≤r*0 := by rwa [eq,AwgnFieldToolkit.mul_zero]
    have G := positive_scale_le_cancel rp mm
    grind only
  have EY g k : dot (E g) (y k)=0 :=
    Fin.cases (motive:=fun g=>dot (E g) (y k)=0) (rayY k) (fun a=>ytail a k) g
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  obtain ⟨J,α,_g,_Cal,_gp,αp,αm,αrate,αprobe,_gL,_sr,_CR,_CL⟩ :=
    dual_centered_physical_simplex_opposed_recycled_sevenResidual P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame
      A C (B.am i) (B.am j) Ui v (pk i) (pk j) RA RB r rp opp' iz jz EI
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H τ ts
  have count := B.two_tail_count hq i j ij
  have hs := B.height_count
  have ei4 : e+1≤7 := by dsimp [e];omega
  let d :=7-(e+1)
  have dim : (e+1)+d=7 := by omega
  have key : (1+f)-d=f+h-7 := by omega
  let frame := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  have result := prepared_single_merge_no_guards_terminalSevenResidual frame ω v B.F y U
    (by omega : 0<(B.k i+1)+(B.k j+1)) Um Ui B.fm Fd (fun u a=>L _ _ (yl u a)) E EI EW EY dim
    (fun u a=>L _ _ (P.WL u a)) (fun t=>sp (τ t)) (fun D h=>L _ _ (P.iw D h)) (fun D h a=>L _ _ (P.iv D h a))
    α αp αm αrate αprobe
  rw [key] at result
  rcases result with ⟨⟨out⟩⟩|⟨σ,ss,score⟩
  · exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,score⟩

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
