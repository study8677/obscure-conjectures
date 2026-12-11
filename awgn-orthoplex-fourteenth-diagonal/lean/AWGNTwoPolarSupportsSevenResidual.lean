import AWGNSimplexFamilyTwoPolarNormalSpaceSevenResidual
import AWGNCompactRankOneFamilyRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_succ finSum_zero_size)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg)

theorem negative_frame_dot_eq_sumSevenResidual {d q : Nat} (D : Fin q→Fin d→R) (c : Fin q→R) (y : Fin d→R) :
    dot (fun j=> -(coordinates D c j)) y=finSum (fun j=>c j*(-dot (D j) y)) := by
  rw [show (fun j=> -(coordinates D c j))=(fun j=>(-1:R)*coordinates D c j) by funext j;grind only,
    dot_scale_left_real,dot_comm (coordinates D c),dot_coordinates,←AwgnFieldProjection.finSum_scale]
  congr 1
  funext j
  rw [dot_comm y]
  grind only

theorem negative_frame_nonnegative_dotSevenResidual {d q : Nat} (D : Fin q→Fin d→R) (c : Fin q→R)
    (c0 : ∀ j,0≤c j) (y : Fin d→R) (pol : ∀ j,dot (D j) y≤0) :
    0≤dot (fun j=> -(coordinates D c j)) y := by
  rw [negative_frame_dot_eq_sumSevenResidual]
  exact AwgnFieldProjection.finSum_nonneg _ (fun j=>mul_nonneg (c0 j) (by have h:=pol j;grind only))

theorem zero_negative_frame_dot_kills_supported_polarSevenResidual {d q : Nat} (D : Fin q→Fin d→R) (c : Fin q→R)
    (c0 : ∀ j,0≤c j) (y : Fin d→R) (pol : ∀ j,dot (D j) y≤0)
    (eq : dot (fun j=> -(coordinates D c j)) y=0) (a : Fin q) (ap : 0<c a) :
    dot (D a) y=0 := by
  let L := fun j=>c j*(-dot (D j) y)
  have L0 j : 0≤L j := mul_nonneg (c0 j) (by have h:=pol j;grind only)
  have H := nonnegative_finSum_term_le L L0 a
  rw [←negative_frame_dot_eq_sumSevenResidual D c y,eq] at H
  by_cases E : dot (D a) y=0
  · exact E
  · have tmp := pol a
    have N : 0<L a := mul_pos ap (by grind only)
    grind only

theorem orthogonal_negative_two_polar_supportsSevenResidual {d : Nat} (D : Fin 2→Fin d→R) (DI : AwgnFieldProjection.CoordinateIndependent D)
    (dp : ∀ j,0<dot (D j) (D j))
    (c e : Fin 2→R) (c0 : ∀ j,0≤c j) (e0 : ∀ j,0≤e j)
    (xp : ∃ a,0<c a) (yp : ∃ a,0<e a)
    (cs : ∀ i j,c i=0→0<c j→dot (D i) (D j)=0)
    (ye : ∀ i,dot (D i) (fun j=> -(coordinates D e j))≤0)
    (xy : dot (fun j=> -(coordinates D c j)) (fun j=> -(coordinates D e j))=0) :
    dot (D 0) (D 1)=0 ∧ ∀ a,0<c a→e a=0 := by
  let y := fun j=> -(coordinates D e j)
  have kill i : 0<c i→dot (D i) y=0 :=
    zero_negative_frame_dot_kills_supported_polarSevenResidual D c c0 y ye xy i
  have sum i : dot (D i) y= -(e 0*dot (D i) (D 0)+e 1*dot (D i) (D 1)) := by
    rw [show y=(fun j=>(-1:R)*coordinates D e j) by funext j;dsimp [y];grind only,
      dot_scale_right_real,dot_coordinates,finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
    grind only
  have zero : dot (D 0) (D 1)=0 := by
    by_cases H : dot (D 0) (D 1)=0
    · exact H
    · exfalso
      have pairOf i j : i≠j→dot (D i) (D j)=0→False := by
        refine Fin.cases (motive:=fun i=>i≠j→dot (D i) (D j)=0→False) ?_ ?_ i
        · refine Fin.cases (motive:=fun j=>(0:Fin 2)≠j→dot (D 0) (D j)=0→False) ?_ ?_ j
          · intro k _;exact k rfl
          · intro j _ K
            obtain rfl : j=0 := Subsingleton.elim _ _
            exact H K
        · intro i
          obtain rfl : i=0 := Subsingleton.elim _ _
          refine Fin.cases (motive:=fun j=>(1:Fin 2)≠j→dot (D 1) (D j)=0→False) ?_ ?_ j
          · intro _ K;exact H ((dot_comm _ _).trans K)
          · intro j k _
            obtain rfl : j=0 := Subsingleton.elim _ _
            exact k rfl
      have sep i : 0<c i := by
        obtain ⟨j,jp⟩ := xp
        have I := c0 i
        by_cases z : c i=0
        · have K := cs i j z jp
          have ne : i≠j := fun eq=>by subst j;grind only
          exact False.elim (pairOf i j ne K)
        · grind only
      have yy : dot y y=0 := by
        rw [show y=(fun j=> -(coordinates D e j)) from rfl,negative_frame_dot_eq_sumSevenResidual]
        have Z : (fun j=>e j * (- dot (D j) y))=(fun _=>0) := by
          funext j;rw [kill j (sep j)];grind only
        rw [Z,AwgnFieldProjection.finSum_zero]
      obtain ⟨i,ep⟩ := yp
      have yyEval j := AwgnFieldProjection.dot_self_eq_zero y yy j
      have y0 : y=(fun _=>0) := funext yyEval
      have S j : (coordinates D e) j=0 := by have E := congrFun y0 j;change -(coordinates D e j)=0 at E;grind only
      have eZ := DI e S i
      grind only
  refine ⟨zero,?_⟩
  intro a ap
  refine Fin.cases (motive:=fun a=>dot (D a) y=0→e a=0) ?_ ?_ a (kill a ap)
  · intro K
    rw [sum,zero,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at K
    have p := dp 0
    have en := e0 0
    by_cases E : e 0=0
    · exact E
    · have P := mul_pos (show 0<e 0 by grind only) p
      grind only
  · intro i K
    obtain rfl : i=0 := Subsingleton.elim _ _
    have zer : dot (D 1) (D 0)=0 := (dot_comm _ _).trans zero
    have K' : dot (D 1) y=0 := K
    rw [sum,zer,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] at K'
    have p := dp 1
    have en := e0 1
    by_cases E : e 1=0
    · exact E
    · have P := mul_pos (show 0<e 1 by grind only) p
      grind only

set_option maxHeartbeats 4500000 in
theorem compact_two_polar_family_routesSevenResidual {a : Type} {d : Nat}
    (U P : Nat→a→Fin d→R) (K : R) (w : Nat→a→R) (W : a→R)
    (x : a→Fin d→R) (D : Fin 2→Fin d→R)
    (DI : AwgnFieldProjection.CoordinateIndependent D) (dp : ∀ j,0<dot (D j) (D j))
    (c : a→Fin 2→R) (c0 : ∀ i a,0≤c i a)
    (xe : ∀ i,x i=(fun j=> -(coordinates D (c i) j)))
    (sep : ∀ i a b,c i a=0→0<c i b→dot (D a) (D b)=0)
    (xp : ∀ i,W i=0→∃ a,0<c i a)
    (polar : ∀ i a,dot (D a) (x i)≤0)
    (wp : ∀ t i,0<w t i) (W0 : ∀ i,0≤W i)
    (wL : ∀ i,RealConverges (fun t=>w t i) (W i))
    (PL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (x i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    ((∀ i,0<W i) ∧ ∀ i j,i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    ((∃ b,W b=0 ∧ (∀ j,j≠b→0<W j) ∧ (∀ j,j≠b→∀ a,0<c b a→dot (D a) (x j)=0)) ∨
     ∃ b e,b≠e ∧ W b=0 ∧ W e=0 ∧ dot (D 0) (D 1)=0 ∧
      (∀ a,0<c b a→c e a=0) ∧ (∀ i,i≠b→i≠e→0<W i ∧ x i=(fun _=>0))) := by
  classical
  have pos i j : 0≤dot (x i) (x j) := by
    rw [xe i]
    exact negative_frame_nonnegative_dotSevenResidual D (c i) (c0 i) _ (polar j)
  have ortho i j (ne : i≠j) (z : W i=0) : dot (x i) (x j)=0 := by
    have H := normalized_relative_pair_score_nonpositive (fun t=>dot (U t i) (U t j))
      (fun t=>P t i) (fun t=>P t j) (fun t=>w t i) (fun t=>w t j) K (W i) (W j)
      (x i) (x j) (rel i j ne) (fun t=>le_of_lt (wp t i)) (fun t=>le_of_lt (wp t j)) (wL i) (wL j)
      (by rw [z,AwgnFieldToolkit.zero_mul]) (PL i) (PL j)
    have p := pos i j
    grind only
  have kill i j (ne : i≠j) (z : W i=0) a (ap : 0<c i a) : dot (D a) (x j)=0 := by
    have E := ortho i j ne z
    rw [xe i] at E
    exact zero_negative_frame_dot_kills_supported_polarSevenResidual D (c i) (c0 i) _ (polar j) E a ap
  by_cases all : ∀ i,0<W i
  · left
    refine ⟨all,?_⟩
    intro i j ne
    have L k l : RealConverges (fun t=>P t k l) (x k l/W k) :=
      recovery_limit_when_weight_positive _ _ _ _ (all k) (wL k) (PL k l)
    have H := limit_dot _ _ _ _ (L i) (L j)
    have Ei : (fun l=>x i l/W i)=(fun l=>(1/W i)*x i l) := by funext l;grind only
    have Ej : (fun l=>x j l/W j)=(fun l=>(1/W j)*x j l) := by funext l;grind only
    rw [Ei,Ej,dot_scale_left_real,dot_scale_right_real] at H
    exact ⟨_,mul_nonneg (le_of_lt (inverse_positive_of_positive _ (all i)))
      (mul_nonneg (le_of_lt (inverse_positive_of_positive _ (all j))) (pos i j)),
      relative_score_tail_limit (rel i j ne) H⟩
  · right
    obtain ⟨b,bz⟩ : ∃ b,W b=0 := by
      by_cases H : ∃ b,W b=0
      · exact H
      · exact False.elim (all (fun i=>by
          have N : W i≠0 := fun e=>H ⟨i,e⟩
          have B := W0 i
          grind only))
    by_cases sec : ∃ e,e≠b ∧ W e=0
    · right
      obtain ⟨e,eb,ez⟩ := sec
      have be := Ne.symm eb
      have E := ortho b e be bz
      rw [xe b,xe e] at E
      have P := polar e
      rw [xe e] at P
      obtain ⟨cross,dis⟩ := orthogonal_negative_two_polar_supportsSevenResidual D DI dp (c b) (c e)
        (c0 b) (c0 e) (xp b bz) (xp e ez) (sep b) P E
      refine ⟨b,e,be,bz,ez,cross,dis,?_⟩
      obtain ⟨s,sp⟩ := xp b bz
      obtain ⟨t,tp⟩ := xp e ez
      have st : s≠t := by
        intro h
        subst t
        have A := dis s sp
        grind only
      have cover : ∀ (i j : Fin 2),i≠j→∀ a,a=i ∨ a=j := by decide
      intro i ib ie
      have L a : dot (D a) (x i)=0 := by
        rcases cover s t st a with h|h
        · rw [h];exact kill b i (Ne.symm ib) bz s sp
        · rw [h];exact kill e i (Ne.symm ie) ez t tp
      have x0 : x i=(fun _=>0) := by
        have E := negative_frame_dot_eq_sumSevenResidual D (c i) (x i)
        rw [←xe i] at E
        have H : (fun a=>c i a* -dot (D a) (x i))=(fun _=>0) := by
          funext a;rw [L a];grind only
        rw [H,AwgnFieldProjection.finSum_zero] at E
        exact funext (AwgnFieldProjection.dot_self_eq_zero (x i) E)
      refine ⟨?_,x0⟩
      by_cases wz : W i=0
      · obtain ⟨a,ap⟩ := xp i wz
        have X := xe i
        rw [x0] at X
        have z j : coordinates D (c i) j=0 := by have H := congrFun X j;change 0= -(coordinates D (c i) j) at H;grind only
        have C := DI (c i) z a
        grind only
      · have H := W0 i
        grind only
    · left
      refine ⟨b,bz,?_,?_⟩
      · intro j jb
        have Z : W j≠0 := fun e=>sec ⟨j,jb,e⟩
        have H := W0 j
        grind only
      · intro j jb a ap
        exact kill b j (Ne.symm jb) bz a ap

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
