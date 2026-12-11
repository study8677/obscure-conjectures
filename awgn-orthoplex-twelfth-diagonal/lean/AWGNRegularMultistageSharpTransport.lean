import AWGNNestedOldCrossPhysical
import AWGNNestedCompactGaugeGap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2100000 in
theorem nested_directed_sharp_common_rescale
    (s u v U V D a : Nat→R) (lo hi : R)
    (ap : ∀ t,0<a t) (lp : 0<lo) (h0 : 0≤hi)
    (low : ∀ t,lo*a t*u t≤U t) (high : ∀ t,V t≤hi*a t*v t)
    (old : NestedDirectedSharpGauges s u v D) :
    NestedDirectedSharpGauges s U V D := by
  obtain ⟨⟨g,h,eta,l,H,C,gp,hp,ep,lp',H0,C0,L,Uv,bd,room⟩⟩ := old
  refine ⟨⟨g,h,(fun t=>a t*eta t),lo*l,hi*H,C,gp,hp,(fun t=>mul_pos (ap t) (ep t)),
    mul_pos lp lp',mul_nonneg h0 H0,C0,?_,?_,bd,room⟩⟩
  · intro t
    have eq := L t
    have H := AwgnFieldToolkit.le_trans (mul_le_mul_of_nonneg_left eq (le_of_lt (mul_pos lp (ap t)))) (low t)
    grind only
  · intro t
    have eq := Uv t
    have H := AwgnFieldToolkit.le_trans (high t) (mul_le_mul_of_nonneg_left eq (mul_nonneg h0 (le_of_lt (ap t))))
    grind only

set_option maxHeartbeats 2800000 in
theorem multistage_regular_old_new_sharp {a b d : Nat}
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R) (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (s g q : Nat→R) (z : Nat→Fin b→R) (K : R) (L C : Fin b→R)
    (gp : ∀ t,0<g t) (qp : ∀ t,0<q t) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (zp : ∀ t i,0<z t i) (bp : ∀ t i,0<β t i) (cp : ∀ i,0<C i)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (cap : ∀ t i j,dot (A t i) (B t j)≤K)
    (crossL : ∀ j,RealConverges (fun t=>q t*z t j*(K-dot (coordinates (A t) (α t)) (B t j))) (L j))
    (cal : ∀ j,RealConverges (fun t=>q t*β t j/z t j) (C j))
    (old : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (zroom : ∀ j,RealConverges (fun t=>s t/z t j) 0) :
    ∀ i j,NestedDirectedSharpGauges s (fun t=>α t i) (fun t=>β t j) (fun t=>K-dot (A t i) (B t j)) ∧
      NestedDirectedSharpGauges s (fun t=>β t j) (fun t=>α t i) (fun t=>K-dot (B t j) (A t i)) := by
  intro i j
  have E t : (q t/(1:R))*β t j/z t j=q t*β t j/z t j := by grind only
  exact nested_physical_old_cross_singleton_packets A (fun t=>B t j) α α s q (fun _=>1) (fun t=>z t j)
    (fun t=>β t j) K (L j) (C j) ap am qp (fun _=>by grind only) (fun t=>zp t j) (fun t=>bp t j)
    (cp j) (fun t i=>by have H:=ap t i;grind only) (fun t i=>by have H:=ap t i;grind only)
    (fun t i=>cap t i j) (crossL j) (by simpa only [E] using cal j)
    (fun i=>nested_fine_room_product s g q (fun t=>α t i) gp qp (fun t=>ap t i) (old i) gap) (zroom j) i

set_option maxHeartbeats 3100000 in
theorem multistage_regular_new_new_sharp {d : Nat}
    (A B : Nat→Fin d→R) (u v : Fin d→R)
    (s q x y α β : Nat→R) (K L M : R)
    (qp : ∀ t,0<q t) (xp : ∀ t,0<x t) (yp : ∀ t,0<y t)
    (ap : ∀ t,0<α t) (bp : ∀ t,0<β t) (Lp : 0<L) (Mp : 0<M)
    (xL : RealConverges x 0) (yL : RealConverges y 0)
    (uL : ∀ j,RealConverges (fun t=>x t*A t j) (u j))
    (vL : ∀ j,RealConverges (fun t=>y t*B t j) (v j))
    (ca : RealConverges (fun t=>q t*α t/x t) L) (cb : RealConverges (fun t=>q t*β t/y t) M)
    (rx : RealConverges (fun t=>s t/x t) 0) (ry : RealConverges (fun t=>s t/y t) 0) :
    NestedDirectedSharpGauges s α β (fun t=>K-dot (A t) (B t)) ∧
    NestedDirectedSharpGauges s β α (fun t=>K-dot (B t) (A t)) := by
  let η := fun t=>1/q t
  have ηp t : 0<η t := inverse_positive_of_positive _ (qp t)
  have cal (a z : Nat→R) (zp : ∀ t,0<z t) (C : R)
      (h : RealConverges (fun t=>q t*a t/z t) C) :
      RealConverges (fun t=>a t/(η t*z t)) C := by
    have eq t : a t/(η t*z t)=q t*a t/z t := by
      have I := div_mul_cancel (a:=1) (show q t≠0 by have Q := qp t;grind only)
      have J := div_mul_cancel (a:=q t*a t) (show z t≠0 by have Q:=zp t;grind only)
      have P := mul_pos (ηp t) (zp t)
      have G := div_mul_cancel (a:=a t) (show η t*z t≠0 by grind only)
      have V := div_mul_cancel (a:=1) (show η t*z t≠0 by grind only)
      change η t*q t=1 at I
      have E : a t/(η t*z t)*(η t*z t)=(q t*a t/z t)*(η t*z t) := by grind only
      have X := congrArg (fun u:R=>u*(1/(η t*z t))) E
      grind only
    simpa only [eq] using h
  obtain ⟨la,ha,lap,hap,al,ah⟩ := nested_gauge_calibration_from_ratio α (fun t=>η t*x t)
    L ap (fun t=>mul_pos (ηp t) (xp t)) Lp (cal α x xp L ca)
  obtain ⟨lb,hb,lbp,hbp,bl,bh⟩ := nested_gauge_calibration_from_ratio β (fun t=>η t*y t)
    M bp (fun t=>mul_pos (ηp t) (yp t)) Mp (cal β y yp M cb)
  have dL := limit_dot _ _ _ _ uL vL
  have KL := limit_mul _ _ _ _ (limit_mul _ _ _ _ xL yL) (limit_const K)
  have D : RealConverges (fun t=>x t*y t*(K-dot (A t) (B t))) (-(dot u v)) := by
    have V := limit_sub _ _ _ _ KL dL
    have eq t : x t*y t*K-dot (fun j=>x t*A t j) (fun j=>y t*B t j)=x t*y t*(K-dot (A t) (B t)) := by
      rw [dot_scale_left_real,dot_scale_right_real]
      grind only
    simpa only [eq,AwgnFieldToolkit.zero_mul,show (0:R)-dot u v= -(dot u v) by grind only] using V
  obtain ⟨C,Cp,bd⟩ := dual_global_positive_bound_of_convergence _ _ D
  apply nested_sharp_gauges_both_orientations s α β x y η A B K la lb ha hb C xp yp ηp
    lap lbp (le_of_lt hap) (le_of_lt hbp) (le_of_lt Cp) ?_ ?_ ?_ ?_ ?_ rx ry
  · intro t;have H:=al t;grind only
  · intro t;have H:=ah t;grind only
  · intro t;have H:=bl t;grind only
  · intro t;have H:=bh t;grind only
  · intro t
    have H := bd t
    have Q := (realAbs_bounds (x t*y t*(K-dot (A t) (B t)))).2.2
    grind only

set_option maxHeartbeats 2900000 in
theorem nested_pair_coarse_common_rescale
    (s u v U V Ni Nj a : Nat→R)
    (ap : ∀ t,0<a t)
    (lo : ∀ t,a t*u t≤2*U t) (hi : ∀ t,V t≤2*(a t*v t))
    (old : NestedPairCoarseGauges s u v Ni Nj) :
    NestedPairCoarseGauges s U V Ni Nj := by
  obtain ⟨⟨la,ai,aj,L,P,lp,aip,ajp,L0,low,high,lN,pN,room⟩⟩ := old
  let Λ := fun t=>a t*la t
  let ai' := fun t=>ai t/2
  let aj' := fun t=>2*aj t
  let L' := fun t=>2*L t
  let P' := fun t=>2*P t
  refine ⟨⟨Λ,ai',aj',L',P',(fun t=>mul_pos (ap t) (lp t)),?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t
    dsimp [ai']
    exact (dual_positive_quantities_nonzero _ _ (aip t) (by grind only)).2.2.2
  · intro t
    exact mul_pos (by grind only) (ajp t)
  · exact fun t=>mul_nonneg (by grind only) (L0 t)
  · intro t
    have H := mul_le_mul_of_nonneg_left (low t) (le_of_lt (ap t))
    have J := lo t
    dsimp [Λ,ai']
    grind only
  · intro t
    have H := mul_le_mul_of_nonneg_left (high t) (le_of_lt (ap t))
    have J := hi t
    dsimp [Λ,aj']
    grind only
  · intro t
    have H := lN t
    dsimp [L',ai']
    grind only
  · intro t
    have H := mul_le_mul_of_nonneg_left (pN t) (show (0:R)≤2 by grind only)
    dsimp [aj',P']
    grind only
  · have E t : s t*s t*L' t*P' t=4*(s t*s t*L t*P t) := by dsimp [L',P'];grind only
    simpa only [E] using dual_scale_const_limit _ 4 room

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
