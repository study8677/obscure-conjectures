import AWGNTwelfthMixedDisjointGeometry
import AWGNTwoAlignedHistoricalOpposedClosed
import AWGNGuardFullNormalSpanning

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem TenthLowFamilyLabelsSixResidual.mixed_disjoint_guard_tail_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (rk : (B.k i+B.k j)+B.k k=3) (d e : Fin B.b) (de : d≠e)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q)
    (op : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0)
    (oq : ∀ a,(P.cov j).pk.val a+q*v (B.D e) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) :
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨
    ∃ (A : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites i d) (B.activatesOneProbes i d))
      (C : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites j e) (B.activatesOneProbes j e))
      (time : ∀ t,C.σ t=A.σ t) (σ : Nat→Nat) (_ss : StrictSteps σ)
      (PA : HistoricalCompactOn A P.W0 ω v σ)
      (PC : HistoricalCompactOn (C.withExactScheduleSix A.σ time) P.W0 ω v σ),
      (∀ a b,B.activatesOneSites i d a≠B.activatesOneSites j e b) ∧
      (∀ a b,dot (B.activatesOneProbes i d a) (B.activatesOneProbes j e b)=0) ∧
      (∀ a,y a=(fun _=>0)) ∧ (P.cov k).pk.weight=0 ∧
      ((PA.weight=0 ∧ PositivePairCancellation PA.val (P.cov k).pk.val ∧ 0<PC.weight ∧ PC.val=(fun _=>0)) ∨
        (PC.weight=0 ∧ PositivePairCancellation PC.val (P.cov k).pk.val ∧ 0<PA.weight ∧ PA.val=(fun _=>0))) := by
  classical
  let good := fun D=>D∈base
  obtain ⟨A,C,time,sep,ort,σ,ss,pa,pc'⟩ := B.mixed_disjoint_guard_histories_aligned P i j ij d e de y yl iz jz r q rp qp op oq K0 sp
  obtain ⟨PA⟩ := pa
  obtain ⟨PC⟩ := pc'
  let E := B.activatesOneProbes i d
  let V := B.activatesOneProbes j e
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors (joinVectors E V) T
  obtain ⟨sz,EI,WE,xA,xC,xk,ye⟩ := B.mixed_disjoint_guard_normal_geometry P i j k ik jk rk d e y yl iz jz r q rp qp op oq sp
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
  have yw a b : dot (P.W0 b) (y a)=0 := geom.2.2 _ (B.fm a) _ (yl a) b
  rcases aligned_disjoint_histories_normal_line_six P.W P.W0 Z P.o good s K P.H P.Q P.S P.G sp P.frame
    L (lm i d) J (lm j e) sep (B.A k) (B.am k) kl kj v ω p E V A C time B.F B.fm B.fi fl fj (fun a=>B.fa a k)
    y yl E5 geom.1 EI WE xk yw (fun a b=>ye b a) σ ss PA PC xA xC with done|rest
  · exact Or.inl done
  obtain ⟨a,b,ne,az,bz,⟨t,tp,rel⟩,score,other,y0⟩ := rest
  let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PC.weight (fun _ : Fin 1=>p.weight))
  let X : Fin 3→Fin (n+6)→R := Fin.cases PA.val (Fin.cases PC.val (fun _ : Fin 1=>p.val))
  have za : Ω a=0 := az
  have zb : Ω b=0 := bz
  have rr c : X a c+t*X b c=0 := rel c
  have xy (u w : Fin 3) (pr : ∀ a,X u a+t*X w a=0) : PositivePairCancellation (X u) (X w) := by
    exact ⟨1,t,by grind only,tp,fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using pr j⟩
  have yz0 u : y u=(fun _=>0) := (y0 u).1
  have cases : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide
  have both (az : PA.weight=0) (bz : PC.weight=0)
      (op : PositivePairCancellation PA.val PC.val)
      (rel : let τ := fun t=>A.σ (σ t)
         let U := fun t=>coordinates (fun u=>Z (τ t) (L u)) (A.θ (σ t))
         let W := fun t=>coordinates (fun u=>Z (τ t) (J u)) (C.θ (σ t))
         let Pr := fun t=>orthogonalResidual (fun r=>P.W (τ t) (PA.block.p r)) (PA.block.hp t) (U t)
         let Qr := fun t=>orthogonalResidual (fun r=>P.W (τ t) (PC.block.p r)) (PC.block.hp t) (W t)
         RelativeScoreTail (fun t=>dot (U t) (W t)) (fun t=>dot (Pr t) (Qr t)) K)
      (c0 : ∀ j,RealConverges (fun t=>orthogonalResidual (fun a=>P.W (A.σ (σ t)) (p.p a)) (p.h (A.σ (σ t)))
         (coordinates (fun a=>Z (A.σ (σ t)) (B.A k a)) (p.α (A.σ (σ t)))) j) 0) :
      Nonempty (StableGroupTargetWitness 2 good Z B.F) := by
    obtain ⟨ratio,ratiop,opp⟩ := positive_pair_ratio op
    have anti : PA.val=(fun j=> -(ratio*PC.val j)) := funext (fun j=>by have R1:=opp j;grind only)
    have nz : ∀ (x : Fin (n+6)→R),coordSize x=1→∃ j,x j≠0 := by
      intro x m
      apply Classical.byContradiction
      intro no
      have z : x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
      rw [z] at m
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
      grind only
    have an := nz PA.val (by have h:=PA.mass;rw [az,AwgnFieldToolkit.zero_add] at h;exact h)
    have cn := nz PC.val (by have h:=PC.mass;rw [bz,AwgnFieldToolkit.zero_add] at h;exact h)
    let EV := joinVectors E V
    have evI : CoordinateIndependent EV := by
      have qi : CoordinateIndependent Q := independent_rows_cast sz _ EI
      have q := independent_left_rows (n:=B.k k) Q qi
      change CoordinateIndependent (fun a=>joinVectors EV T (Fin.castAdd (B.k k) a)) at q
      simpa only [joinVectors,Fin.addCases_left] using q
    have cx j : dot (EV j) PC.val=0 := by
      have h := xC (Fin.cast sz (Fin.castAdd (B.k k) j))
      change dot (E5 (Fin.cast sz (Fin.castAdd (B.k k) j))) PC.val=0 at h
      have ex : Fin.cast sz.symm (Fin.cast sz (Fin.castAdd (B.k k) j))=Fin.castAdd (B.k k) j := Fin.ext rfl
      change dot (Q (Fin.cast sz.symm (Fin.cast sz (Fin.castAdd (B.k k) j)))) PC.val=0 at h
      rw [ex] at h
      change dot (joinVectors EV T (Fin.castAdd (B.k k) j)) PC.val=0 at h
      simpa only [joinVectors,Fin.addCases_left] using h
    have pp : 0<dot PC.val PC.val := by
      obtain ⟨j,ne⟩ := cn
      have ge := AwgnFieldProjection.dot_self_nonneg PC.val
      apply Classical.byContradiction
      intro no
      exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
    have pi : CoordinateIndependent (Fin.cases PC.val EV) := independent_orthogonal_cons _ _ pp evI
      (fun j=>(dot_comm _ _).trans (cx j))
    let Hd := joinVectors P.W0 E5
    have hi : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 EI WE
    have hp j : dot (Hd j) PC.val=0 := Fin.addCases (motive:=fun j=>dot (Hd j) PC.val=0)
      (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_left] using PC.orthW j)
      (fun j=>by simp only [Hd,joinVectors,Fin.addCases_right]; exact xC j) j
    have span x (w : ∀ j,dot (P.W0 j) x=0) (u : ∀ j,dot (Fin.cases PC.val EV j) x=0)
        (c : ∀ a,dot (v (B.A k a)) x=0) : x=(fun _=>0) := by
      apply full_normal_guard_orthogonal_zero Hd hi (fun _ : Fin 1=>PC.val)
        (one_row_independent_of_positive _ pp) (fun j _=>hp j)
        (fun j l ne=>(ne (Subsingleton.elim j l)).elim) x _ (fun _=>u 0)
      intro j
      refine Fin.addCases (motive:=fun j=>dot (Hd j) x=0)
        (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_left] using w j) ?_ j
      intro j
      simp only [Hd,joinVectors,Fin.addCases_right,E5]
      exact Fin.addCases (motive:=fun j=>dot (Q j) x=0)
        (fun l=>by
          have h := u l.succ
          change dot (EV l) x=0 at h
          change dot (joinVectors EV T (Fin.castAdd (B.k k) l)) x=0
          simpa only [joinVectors,Fin.addCases_left] using h)
        (fun l=>by simpa only [Q,T,joinVectors,Fin.addCases_right] using c l.succ) (Fin.cast sz.symm j)
    exact aligned_historical_heads_opposed_closed_six A C time σ ss PA PC (lm i d) (lm j e) (li i d) (li j e)
      sep 0 ratio ratiop az bz anti an cn pi (B.A k) (B.am k) kl kj (B.az k) (B.l k) (B.lp k) (B.lz k) p B.F
      B.fm fl fj (fun a=>B.fa a k) span P.WL sp P.iw P.iv rel c0 (fun u a=>by rw [←congrFun (yz0 u) a];exact limit_along_strict_steps _ _ (yl u a) _ (strict_steps_compose_sequences A.σ σ A.ss ss))
  rcases cases a with rfl|rfl|rfl <;> rcases cases b with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact Or.inr (Or.inl (both za zb (xy 0 1 rr) score (other 2 (by decide) (by decide)).2.2))
  · exact Or.inr (Or.inr ⟨A,C,time,σ,ss,PA,PC,sep,ort,yz0,zb,Or.inl ⟨za,xy 0 2 rr,(other 1 (by decide) (by decide)).1,(other 1 (by decide) (by decide)).2.1⟩⟩)
  · have opp : PositivePairCancellation PA.val PC.val := by
      refine ⟨t,1,tp,by grind only,fun a=>?_⟩
      have h := rr a
      change PC.val a+t*PA.val a=0 at h
      grind only
    exact Or.inr (Or.inl (both zb za opp (relative_score_tail_swap_dot _ _ _ _ K score) (other 2 (by decide) (by decide)).2.2))
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr ⟨A,C,time,σ,ss,PA,PC,sep,ort,yz0,zb,Or.inr ⟨za,xy 1 2 rr,(other 0 (by decide) (by decide)).1,(other 0 (by decide) (by decide)).2.1⟩⟩)
  · have op : PositivePairCancellation PA.val p.val := by
      refine ⟨t,1,tp,by grind only,fun a=>?_⟩
      have h := rr a
      change p.val a+t*PA.val a=0 at h
      grind only
    exact Or.inr (Or.inr ⟨A,C,time,σ,ss,PA,PC,sep,ort,yz0,za,Or.inl ⟨zb,op,(other 1 (by decide) (by decide)).1,(other 1 (by decide) (by decide)).2.1⟩⟩)
  · have op : PositivePairCancellation PC.val p.val := by
      refine ⟨t,1,tp,by grind only,fun a=>?_⟩
      have h := rr a
      change p.val a+t*PC.val a=0 at h
      grind only
    exact Or.inr (Or.inr ⟨A,C,time,σ,ss,PA,PC,sep,ort,yz0,za,Or.inr ⟨zb,op,(other 0 (by decide) (by decide)).1,(other 0 (by decide) (by decide)).2.1⟩⟩)
  · exact (ne rfl).elim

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
