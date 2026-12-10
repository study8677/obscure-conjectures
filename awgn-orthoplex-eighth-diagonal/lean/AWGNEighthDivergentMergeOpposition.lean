import AWGNEighthBoundedMergePolarClique
import AWGNCommonLineCoordinates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 2200000 in
theorem divergent_merged_macro_singleton_opposition {h : Nat}
    (E : Fin h→Fin (h+1)→R) (ei : CoordinateIndependent E)
    (U P Y : Nat→Fin (h+1)→R) (p y : Fin (h+1)→R)
    (w d : Nat→R) (K : R)
    (w0 : ∀ t,0≤w t) (d0 : ∀ t,0≤d t) (wL : RealConverges w 0) (dL : RealConverges d 0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (yL : ∀ j,RealConverges (fun t=>d t*Y t j) (y j))
    (pn : ∀ j,dot (E j) p=0) (yn : ∀ j,dot (E j) y=0)
    (pp : 0<dot p p) (yp : 0<dot y y)
    (UY : RelativeScoreTail (fun t=>dot (U t) (Y t)) (fun t=>dot (P t) (Y t)) K) :
    ∃ c:R,0<c ∧ (∀ j,p j= -(c*y j)) ∧ dot p y<0 := by
  have pol : dot p y≤0 :=
    normalized_relative_pair_score_nonpositive _ P Y w d K 0 0 p y UY w0 d0 wL dL
      (by grind only) pL yL
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E ei
  let Z : Fin 2→Fin (h+1)→R := Fin.cases p (fun _=>y)
  have zn i : ∀ j,dot (E j) (Z i)=0 := Fin.cases pn (fun _=>yn) i
  have same i j : dot (Z i) (Z j)=D (Z i) 0*D (Z j) 0 := by
    rw [←pres _ _ (zn i)]
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨x,r,xp,RZ⟩ := rank_one_gram_common_vectors Z (fun i=>D (Z i) 0) same y yp
  have pE : p=(fun j=>r 0*x j) := funext (RZ 0)
  have yE : y=(fun j=>r 1*x j) := funext (RZ 1)
  have sign : dot p y=dot x x*(r 0*r 1) := by
    rw [pE,yE,dot_scale_left_real,dot_scale_right_real]
    grind only
  have nonz (z : Fin (h+1)→R) (a : R) (nz : 0<dot z z) (zE : z=(fun j=>a*x j)) : a≠0 := by
    intro H
    rw [zE,H] at nz
    simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.dot_zero_right] at nz
    grind only
  have qn := nonz p (r 0) pp pE
  have yn := nonz y (r 1) yp yE
  have c0 : r 0*r 1<0 := by
    by_cases H : 0<r 0*r 1
    · have Z := mul_pos xp H
      grind only
    · grind only
  have neg : dot p y<0 := by
    have Z := mul_pos xp (show 0< -(r 0*r 1) by grind only)
    grind only
  let c := -(r 0/r 1)
  have sqp : 0<r 1*r 1 := by
    by_cases Hp : 0<r 1
    · exact mul_pos Hp Hp
    · have G : 0< -(r 1) := by grind only
      have J := mul_pos G G
      grind only
  have cpos : 0<c := by
    have H := mul_pos (show 0< -(r 0*r 1) by grind only) (inverse_positive_of_positive _ sqp)
    have J := div_mul_cancel (a:=1) yn
    dsimp [c]
    grind only
  refine ⟨c,cpos,fun j=>?_,neg⟩
  rw [pE,yE]
  have X := div_mul_cancel (a:=r 0) yn
  dsimp [c]
  grind only

set_option maxHeartbeats 2000000 in
theorem opposite_merged_macro_singleton_force_finite_limits_zero {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (ei : CoordinateIndependent E)
    (U P Y : Nat→Fin (h+1)→R) (F : Nat→Fin k→Fin (h+1)→R)
    (p y : Fin (h+1)→R) (f : Fin k→Fin (h+1)→R)
    (w d : Nat→R) (K c : R)
    (w0 : ∀ t,0≤w t) (d0 : ∀ t,0≤d t) (wL : RealConverges w 0) (dL : RealConverges d 0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (yL : ∀ j,RealConverges (fun t=>d t*Y t j) (y j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (yn : ∀ j,dot (E j) y=0) (fn : ∀ i j,dot (E j) (f i)=0)
    (yp : 0<dot y y) (cp : 0<c) (opp : ∀ j,p j= -(c*y j))
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K)
    (YF : ∀ t i,dot (Y t) (F t i)≤K) :
    ∀ i,f i=(fun _=>0) := by
  intro i
  have pF := compact_relative_polar_with_finite _ P (fun t=>F t i) w K p (f i)
    (UF i) w0 wL pL (fL i)
  have yF := projected_polar_from_diverging_anchor Y (fun t=>F t i) d y (f i) K
    d0 dL yL (fL i) (fun t=>YF t i)
  have line : p=(fun j=>(-c)*y j) := by funext j;rw [opp];grind only
  rw [line,dot_scale_left_real] at pF
  have zero : dot y (f i)=0 := by
    by_cases H : dot y (f i)=0
    · exact H
    · have D := mul_pos cp (show 0< -(dot y (f i)) by grind only)
      grind only
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E ei
  have oneDot (a b : Fin 1→R) : dot a b=a 0*b 0 := by
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have dy : 0<D y 0*D y 0 := by rw [←oneDot,pres _ _ yn];exact yp
  have ff : D (f i) 0=0 := by
    rw [←pres _ _ yn,oneDot] at zero
    grind only
  have all : dot (f i) (f i)=0 := by rw [←pres _ _ (fn i),oneDot,ff,AwgnFieldToolkit.zero_mul]
  exact funext (AwgnFieldProjection.dot_self_eq_zero _ all)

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
