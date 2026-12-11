import AWGNFullGuardDuoState
import AWGNTwelfthTwoTailNormalFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 24000000 in
noncomputable def TenthLowFamilyLabelsSixResidual.fullGuardDuoEntry {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hh : h=8)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    FullGuardDuoState (b:=B.b) P.frame P.W0 ω v B.F y := by
  let j : Fin 2→Fin B.q := Fin.cast hq.symm
  have jI : Function.Injective j := fun _ _ h=>Fin.ext (congrArg (fun k : Fin B.q=>k.val) h)
  let good := fun D=>D∈base
  let E i (k : Fin (B.k (j i))) := v (B.A (j i) k.succ)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have oy i k u : dot (E i k) (y u)=0 := by
    let A := B.A (j i)
    have pol a : dot (v (A a)) (y u)≤0 :=
      projected_polar_from_diverging_anchor (fun t=>Z t (A a)) (fun t=>Z t (B.F u))
        (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (A a)) 0) _ _ K
        (fun _=>le_of_lt (compact_weight_positive _ _)) (B.az (j i) a ▸ P.iw _ (B.am (j i) a))
        (P.iv _ (B.am (j i) a)) (yl u)
        (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am (j i) a) (B.fm u) (Ne.symm (B.fa u _ a)))
    exact positive_dependency_polar_is_orthogonal (fun k=>v (A k)) (B.l (j i)) (B.lp (j i)) (B.lz (j i)) (y u) pol k.succ
  have gdv k : ∃ j,v (B.D k) j≠0 := by
    apply Classical.byContradiction
    intro no
    let a : Fin B.b→R := fun i=>if i=k then 1 else 0
    have z x : coordinates (fun k=>v (B.D k)) a x=0 := by
      unfold coordinates
      have e : (fun i=>a i*v (B.D i) x)=(fun _=>0) := by
        funext i
        by_cases h:i=k
        · subst i
          have eq : v (B.D k) x=0 := Classical.byContradiction (fun e=>no ⟨x,e⟩)
          rw [eq,AwgnFieldToolkit.mul_zero]
        · simp only [a,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_zero]
    have h := B.dd a z k
    simp only [a,ite_true] at h
    grind only
  refine {
    τ := id
    ss := (fun t=>Nat.lt_succ_self t)
    ar := (fun i=>B.k (j i)+1)
    apos := (fun _=>Nat.zero_lt_succ _)
    nr := (fun i=>B.k (j i))
    A := (fun i=>B.A (j i))
    E := E
    P := ?_
    hist := ?_
    ag := (fun i=>B.am (j i))
    ai := (fun i=>B.ai (j i))
    aa := (fun i k ne=>B.dis _ _ (fun h=>ne (jI h)))
    fa := (fun u i=>B.fa u (j i))
    EI := (fun i=>B.tail_independent (j i))
    EW := ?_
    EE := ?_
    EY := oy
    D := B.D
    dg := B.dm
    dz := B.dz
    di := B.di
    da := (fun k i=>B.da k (j i))
    df := B.df
    DD := B.dd
    off := B.doff
    DV := gdv
    ED := (fun i k a=>B.ed (j i) k.succ a)
    dim := ?_ }
  · intro i
    exact (P.cov (j i)).pk.fullGuardSideSample (B.az (j i)) (B.l (j i)) (B.lp (j i)) (B.lz (j i))
      (fun z=>(P.cov (j i)).centered P.WL P.frame (B.am (j i)) z (B.lp (j i)) (B.lm (j i)) (B.lz (j i))
        (fun t=>P.iv _ (B.am (j i) t))) id (fun t=>Nat.lt_succ_self t)
      P.WL K0 sp (B.am (j i)) (B.ai (j i)) 0 Fin.succ (B.tail_independent (j i)) P.iw P.iv
  · intro i
    exact ExteriorProbeHistory.ofPositiveCore _ (B.am (j i)) (B.az (j i))
      (B.l (j i)) (B.lp (j i)) (B.lz (j i)) Fin.succ
  · intro i a k
    exact geo.2.1 _ (B.am (j i) k.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (j i) k.succ)) a
  · intro i j' ne k u
    exact B.ao _ _ (fun h=>ne (jI h)) k.succ u.succ
  · have q := B.two_tail_count hq (j 0) (j 1) (fun e=>(by decide : (0:Fin 2)≠1) (jI e))
    have t := B.height_count
    omega
end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
