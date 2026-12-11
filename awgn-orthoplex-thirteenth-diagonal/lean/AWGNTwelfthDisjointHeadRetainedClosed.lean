import AWGNTwelfthMixedDisjointLineDispatch
import AWGNHistoricalCenteredAndPreparedSpareClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem TenthLowFamilyLabelsSixResidual.mixed_disjoint_left_head_retained_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ik : i≠k) (jk : j≠k) (rk : (B.k i+B.k j)+B.k k=3) (d e : Fin B.b) (de : d≠e)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q)
    (op : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0)
    (oq : ∀ a,(P.cov j).pk.val a+q*v (B.D e) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (A : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites i d) (B.activatesOneProbes i d))
    (C : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites j e) (B.activatesOneProbes j e))
    (time : ∀ t,C.σ t=A.σ t)
    (sep : ∀ a b,B.activatesOneSites i d a≠B.activatesOneSites j e b)
    (ort : ∀ a b,dot (B.activatesOneProbes i d a) (B.activatesOneProbes j e b)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn A P.W0 ω v σ)
    (PC : HistoricalCompactOn (C.withExactScheduleSix A.σ time) P.W0 ω v σ)
    (paz : PA.weight=0) (pkz : (P.cov k).pk.weight=0)
    (pkp : PositivePairCancellation PA.val (P.cov k).pk.val)
    (pcp : 0<PC.weight) (pcz : PC.val=(fun _=>0)) (yz : ∀ a,y a=(fun _=>0)) :
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  classical
  let good := fun D=>D∈base
  let E := B.activatesOneProbes i d
  let V := B.activatesOneProbes j e
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors (joinVectors E V) T
  obtain ⟨sz,EI,WE,_xA,_xC,xk,_ye⟩ := B.mixed_disjoint_guard_normal_geometry P i j k ik jk rk d e y yl iz jz r q rp qp op oq sp
    A C time sep ort σ ss PA PC
  let E5 := fun a : Fin 5=>Q (Fin.cast sz.symm a)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let p := (P.cov k).pk
  let L := B.activatesOneSites i d
  let J := B.activatesOneSites j e
  have lm (u : Fin B.q) (g : Fin B.b) a : good (B.activatesOneSites u g a) :=
    Fin.addCases (motive:=fun a=>good (B.activatesOneSites u g a))
      (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.am u a)
      (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using B.dm g) a
  have li (u : Fin B.q) (g : Fin B.b) : Function.Injective (B.activatesOneSites u g) :=
    fin_join_injective_disjoint (B.A u) (fun _ : Fin 1=>B.D g) (B.ai u)
      (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (B.da g u a))
  have dis (X : CentroidBlock m) (u : Fin B.q) (g : Fin B.b) (xs : ∀ a,X≠B.A u a) (xg : X≠B.D g) a :
      X≠B.activatesOneSites u g a :=
    Fin.addCases (motive:=fun a=>X≠B.activatesOneSites u g a)
      (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using xs a)
      (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using xg) a
  have kl a := dis (B.A k a) i d (B.dis k i (Ne.symm ik) a) (Ne.symm (B.da d k a))
  have kj a := dis (B.A k a) j e (B.dis k j (Ne.symm jk) a) (Ne.symm (B.da e k a))
  have fl a := dis (B.F a) i d (B.fa a i) (Ne.symm (B.df d a))
  have fj a := dis (B.F a) j e (B.fa a j) (Ne.symm (B.df e a))
  let τ := fun t=>A.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences A.σ σ A.ss ss
  let Lτ := fun (X : Nat→R) (r : R) (h : RealConverges X r)=>limit_along_strict_steps X r h τ ts
  have g0 : ∀ u a,RealConverges (fun t=>Z (τ t) (B.F u) a) 0 := fun u a=>by
    rw [←congrFun (yz u) a]
    exact Lτ _ _ (yl u a)
  have spare0 a : RealConverges
      (fun t=>orthogonalResidual (fun l=>P.W (τ t) (PC.block.p l)) (PC.block.hp t)
        (coordinates (fun l=>Z (τ t) (J l)) (C.θ (σ t))) a) 0 := by
    have l := recovery_limit_when_weight_positive _ _ _ _ pcp PC.limW (PC.limV a)
    have eq : PC.val a/PC.weight=0 := by rw [congrFun pcz a];grind only
    rwa [eq] at l
  obtain ⟨ratio,ratp,eq⟩ := positive_pair_ratio pkp
  have anti : PA.val=(fun a=> -(ratio*p.val a)) := funext (fun a=>by have H:=eq a;dsimp [p];grind only)
  obtain ⟨ready⟩ := (P.cov k).centered P.WL P.frame (B.am k) pkz (B.lp k) (B.lm k) (B.lz k) (fun u=>P.iv _ (B.am k u))
  let pe := v (B.D e)
  have pr : (P.cov j).pk.val=(fun a=> -(q*pe a)) := funext (fun a=>by have H:=oq a;dsimp [pe];grind only)
  let sponsor := HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp pe q qp jz pr
  let ET := joinVectors E T
  let Rep : Fin ((B.k i+1+B.k k)+1)→Fin (n+6)→R := Fin.cases p.val ET
  have et a b : dot (E a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (E a) (T b)=0)
    (fun a=>by simpa only [E,T,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b.succ)
    (fun _=>by simpa only [E,T,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed k b.succ d) a
  have ei : CoordinateIndependent E := by
    have qi : CoordinateIndependent Q := independent_rows_cast sz _ EI
    have q' := independent_left_rows (n:=B.k k) Q qi
    change CoordinateIndependent (fun a=>joinVectors (joinVectors E V) T (Fin.castAdd (B.k k) a)) at q'
    let EV := joinVectors E V
    change CoordinateIndependent (fun a=>joinVectors EV T (Fin.castAdd (B.k k) a)) at q'
    have ev : CoordinateIndependent EV := by simpa only [joinVectors,Fin.addCases_left] using q'
    have e' := independent_left_rows (n:=B.k j+1) (joinVectors E V) ev
    simpa only [joinVectors,Fin.addCases_left] using e'
  have eti : CoordinateIndependent ET := AwgnFieldProjection.independent_orthogonal_join _ _ ei (B.tail_independent k) et
  have xq u : dot (Q u) p.val=0 := by
    have h := xk (Fin.cast sz u)
    change dot (E5 (Fin.cast sz u)) p.val=0 at h
    change dot (Q (Fin.cast sz.symm (Fin.cast sz u))) p.val=0 at h
    rw [show Fin.cast sz.symm (Fin.cast sz u)=u from Fin.ext rfl] at h
    exact h
  have etp u : dot (ET u) p.val=0 := Fin.addCases (motive:=fun u=>dot (ET u) p.val=0)
    (fun a=>by
      have H := xq (Fin.castAdd (B.k k) (Fin.castAdd (B.k j+1) a))
      simp only [Q,joinVectors,Fin.addCases_left] at H
      simpa only [ET,joinVectors,Fin.addCases_left] using H)
    (fun a=>by
      have H := xq (Fin.natAdd ((B.k i+1)+(B.k j+1)) a)
      simp only [Q,joinVectors,Fin.addCases_right] at H
      simpa only [ET,joinVectors,Fin.addCases_right] using H) u
  have pp : 0<dot p.val p.val := by
    obtain ⟨a,ne⟩ := physical_covering_val_nonzero_of_weight_zero p pkz
    have ge := AwgnFieldProjection.dot_self_nonneg p.val
    apply Classical.byContradiction
    intro no
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have RI : CoordinateIndependent Rep := independent_orthogonal_cons _ _ pp eti
    (fun u=>(dot_comm _ _).trans (etp u))
  let Hd := joinVectors P.W0 E5
  have hi : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 EI WE
  have hp u : dot (Hd u) p.val=0 := Fin.addCases (motive:=fun u=>dot (Hd u) p.val=0)
    (fun u=>by simpa only [Hd,joinVectors,Fin.addCases_left] using p.Wval u)
    (fun u=>by simp only [Hd,joinVectors,Fin.addCases_right]; exact xk u) u
  have kill x (xw : ∀ u,dot (P.W0 u) x=0) (xr : ∀ u,dot (Rep u) x=0)
      (g : dot pe x=0) (xc : ∀ u,dot (v (B.A j u)) x=0) : x=(fun _=>0) := by
    apply full_normal_guard_orthogonal_zero Hd hi (fun _ : Fin 1=>p.val) (one_row_independent_of_positive _ pp)
      (fun u _=>hp u) (fun u v ne=>(ne (Subsingleton.elim u v)).elim) x _ (fun _=>xr 0)
    intro u
    refine Fin.addCases (motive:=fun u=>dot (Hd u) x=0)
      (fun u=>by simpa only [Hd,joinVectors,Fin.addCases_left] using xw u) ?_ u
    intro u
    simp only [Hd,joinVectors,Fin.addCases_right,E5]
    refine Fin.addCases (motive:=fun u=>dot (Q u) x=0) ?_ ?_ (Fin.cast sz.symm u)
    · intro u
      refine Fin.addCases (motive:=fun u=>dot (Q (Fin.castAdd (B.k k) u)) x=0) ?_ ?_ u
      · intro l
        have h := xr (Fin.castAdd (B.k k) l).succ
        change dot (ET (Fin.castAdd (B.k k) l)) x=0 at h
        simp only [ET,joinVectors,Fin.addCases_left] at h
        simpa only [Q,joinVectors,Fin.addCases_left] using h
      · intro l
        simp only [Q,joinVectors,Fin.addCases_left,Fin.addCases_right,V]
        exact Fin.addCases (motive:=fun l=>dot (B.activatesOneProbes j e l) x=0)
          (fun l=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using xc l.succ)
          (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using g) l
    · intro l
      have h := xr (Fin.natAdd (B.k i+1) l).succ
      change dot (ET (Fin.natAdd (B.k i+1) l)) x=0 at h
      simp only [ET,joinVectors,Fin.addCases_right] at h
      simpa only [Q,joinVectors,Fin.addCases_right] using h
  have deA : ∀ a,B.D e≠L a :=
    dis (B.D e) i d (B.da e i) (fun eq=>de (B.di eq).symm)
  have oa a : ∀ b,B.A j a≠L b :=
    dis (B.A j a) i d (fun a' badd=>False.elim (by
      have h := sep (Fin.castAdd 1 a') (Fin.castAdd 1 a)
      have H : B.A i a'≠B.A j a := by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using h
      exact H badd.symm)) (Ne.symm (B.da d j a))
  let Pk := p.rebase τ ts
  have rel := two_prepared_blocks_relative_score (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o good (fun t=>s (τ t))
    (fun t=>sp (τ t)) K P.S L (B.A k) (B.am k) kl
    (fun t=>A.θ (σ t)) (fun t=>p.α (τ t)) (fun t a=>le_of_lt (p.ap (τ t) a)) (fun t=>p.am (τ t))
    PA.block (Pk.asPrepared (fun t=>sp (τ t)))
  exact historical_and_centered_opposed_with_prepared_spare_closed_six A σ ss PA (lm i d) (li i d) 0 K0 sp P.WL P.iw P.iv
    (B.A k) (B.am k) (B.ai k) (fun a b=>Ne.symm (kl b a)) p pkz ready paz ratio ratp anti RI
    (B.D e) (B.dm e) (B.dz e) deA (B.da e k) sponsor oa (B.dis j k jk)
    (B.A j) (B.am j) (B.az j) oa (B.dis j k jk) (B.l j) (B.lp j) (B.lz j) kill
    J (lm j e) (fun i j=>Ne.symm (sep j i)) (fun a b=>Ne.symm (kj b a)) B.F B.fm B.fi fl (fun a=>B.fa a k) fj
    rel (fun t=>C.θ (σ t)) (fun t a=>le_of_lt (C.tp (σ t) a)) (fun t=>C.tm (σ t)) PC.block spare0 g0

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
