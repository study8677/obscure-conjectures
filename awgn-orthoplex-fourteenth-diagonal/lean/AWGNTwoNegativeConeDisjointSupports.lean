import AWGNCompactNegativeRayRoutes

import AWGNGlobalTangentLower
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg)

theorem two_regular_negative_cone_polar_support_disjoint {d : Nat}
    (V : Fin 2→Fin d→R) (c e : Fin 2→R) (x y : Fin d→R)
    (c0 : ∀ i,0≤c i) (e0 : ∀ i,0≤e i)
    (xe : x=(fun j=> -(coordinates V c j))) (ye : y=(fun j=> -(coordinates V e j)))
    (xp : 0<dot x x) (yp : 0<dot y y)
    (pol : ∀ i,dot (V i) x≤0) (mutCap : dot x y≤0)
    (sep : ∀ i j,e i=0→0<e j→dot (V i) (V j)=0)
    (self : ∀ i,0<dot (V i) (V i)) :
    ∃ i j : Fin 2,i≠j ∧ 0<c i ∧ e i=0 ∧ 0<e j ∧ c j=0 ∧ dot (V i) (V j)=0 := by
  have vanish (u : Fin 2→R) (u0 : ∀ i,0≤u i) (z : Fin d→R)
      (ze : z=(fun j=> -(coordinates V u j))) (zp : 0<dot z z) : ∃ i,0<u i := by
    by_cases H : ∃ i,0<u i
    · exact H
    · have E : u=(fun _=>0) := funext (fun i=>by have h:=u0 i;have n : ¬0<u i := fun j=>H ⟨i,j⟩;grind only)
      have U : z=(fun _=>0) := by
        rw [ze,E]
        funext j
        simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
        grind only
      rw [U,AwgnFieldProjection.dot_zero_right] at zp
      grind only
  obtain ⟨i,ic⟩ := vanish c c0 x xe xp
  obtain ⟨j,je⟩ := vanish e e0 y ye yp
  let T := fun k=> -(e k*dot (V k) x)
  have t0 k : 0≤T k := by
    have H := mul_nonneg (e0 k) (show 0≤ -(dot (V k) x) by have P:=pol k;grind only)
    dsimp only [T];grind only
  have sum : finSum T=dot x y := by
    rw [ye,show (fun j=> -(coordinates V e j))=(fun j=>(-1:R)*coordinates V e j) by funext j;grind only,
      dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
    have E : T=(fun k=>(-1:R)*(e k*dot x (V k))) := by funext k;dsimp only [T];rw [dot_comm x];grind only
    rw [E,AwgnFieldProjection.finSum_scale]
  have active k (ek : 0<e k) : dot (V k) x=0 := by
    have cap := finite_sum_entry_le T t0 k
    rw [sum] at cap
    by_cases H : dot (V k) x=0
    · exact H
    · have N := mul_pos ek (show 0< -(dot (V k) x) by have P:=pol k;grind only)
      dsimp only [T] at cap
      grind only
  -- At least one entry of e vanishes; otherwise x is orthogonal to its span
  -- and hence to itself.
  have ez : ∃ k,e k=0 := by
    by_cases H : ∃ k,e k=0
    · exact H
    · have X : dot x x=0 := by
        calc
          dot x x = dot x (fun j=> -(coordinates V c j)) := congrArg (dot x) xe
          _ = -(finSum (fun k=>c k*dot x (V k))) := by
            rw [show (fun j=> -(coordinates V c j))=(fun j=>(-1:R)*coordinates V c j) by funext j;grind only,
              dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
            grind only
          _ = 0 := by
            have E : (fun k=>c k*dot x (V k))=(fun _=>0) := by
              funext k
              rw [dot_comm x,active k (by have h:=e0 k;have nz : e k≠0 := fun q=>H ⟨k,q⟩;grind only),
                AwgnFieldToolkit.mul_zero]
            rw [E,AwgnFieldProjection.finSum_zero]
            grind only
      grind only
  obtain ⟨l,el⟩ := ez
  have lj : l≠j := by intro H;rw [←H,el] at je;grind only
  have cov (q : Fin 2) : q=l ∨ q=j := by
    by_cases H : q.val=l.val
    · exact Or.inl (Fin.ext H)
    · have lr := l.isLt
      have jr := j.isLt
      have qr := q.isLt
      have d := fun e : l.val=j.val=>lj (Fin.ext e)
      exact Or.inr (Fin.ext (by omega))
  have orth := sep l j el je
  have cj : c j=0 := by
    have H := active j je
    rw [xe,show (fun j=> -(coordinates V c j))=(fun j=>(-1:R)*coordinates V c j) by funext j;grind only,
      dot_scale_right_real,AwgnFieldProjection.dot_coordinates] at H
    have E : (fun k=>c k*dot (V j) (V k))=(fun k=>if k=j then c j*dot (V j) (V j) else 0) := by
      funext k
      rcases cov k with rfl|rfl
      · rw [dot_comm (V j),orth,AwgnFieldToolkit.mul_zero]
        simp only [lj,ite_false]
      · simp only [ite_true]
    rw [E,AwgnFieldProjection.finSum_single] at H
    by_cases J : c j=0
    · exact J
    · have P := mul_pos (show 0<c j by have U:=c0 j;grind only) (self j)
      grind only
  have ei : i=l := by
    rcases cov i with h|h
    · exact h
    · rw [h,cj] at ic
      grind only
  exact ⟨l,j,lj,ei ▸ ic,el,je,cj,orth⟩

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
