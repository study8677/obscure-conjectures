import AWGNEighthRegularSpanningSelector
import AWGNCompactRankOneFamilyRoutes
import AWGNRetuneWithPairedCoverCore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 1900000 in
/-- A bounded merged site plus finite receiver sites form a complete
nonnegative limiting clique if a spanning regular normal frame is polar
to their limiting projections. -/
theorem bounded_spanning_regular_any_clique {n d k : Nat}
    (Head : Fin n→Fin (n+d)→R) (HI : CoordinateIndependent Head)
    (V : Fin d→Fin (n+d)→R) (VI : CoordinateIndependent V)
    (Vn : ∀ i j,dot (Head i) (V j)=0)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (M : Nat→Fin k→Fin (n+d)→R) (z : Fin k→Fin (n+d)→R)
    (Zn : ∀ i j,dot (Head i) (z j)=0)
    (pol : ∀ i j,dot (V i) (z j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (z i) (z j))) :
    HasTargetDotEdges k M := by
  obtain ⟨Q,gram,ind⟩ := fixed_normal_subspace_dot_compression Head HI
  have VI' := ind V (fun i j=>Vn j i) VI
  have result := polar_projection_compress_dominance (p:=d) (d:=0)
    (fun i=>Q (V i)) VI'
    (fun i j ne=>by rw [gram (V i) (V j) (fun t=>Vn t i)];exact off i j ne)
    (fun j=>Q (z j))
    (fun i j=>by rw [gram (V i) (z j) (fun t=>Vn t i)];exact pol i j)
  obtain ⟨y,dy⟩ := result
  have H := target_dot_edges_of_compression M y (fun e=>dot (z e.1) (z e.2)) lim
    (fun i j _=>by
      have h:=dy i j
      rwa [gram (z i) (z j) (fun t=>Zn t i)] at h)
  simpa only [Nat.sub_zero] using H

set_option maxHeartbeats 6700000 in
theorem bounded_or_active_support_full_polar_any_family {h d k : Nat}
    (Head : Fin h→Fin (h+d)→R) (HI : CoordinateIndependent Head)
    (V : Fin d→Fin (h+d)→R) (VI : CoordinateIndependent V)
    (Vn : ∀ i j,dot (Head i) (V j)=0)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (U P : Nat→Fin k→Fin (h+d)→R) (K : R)
    (w : Nat→Fin k→R) (Ω : Fin k→R)
    (x : Fin k→Fin (h+d)→R)
    (w0 : ∀ t i,0≤w t i) (Ω0 : ∀ i,0≤Ω i)
    (wL : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (xL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (x i j))
    (mass : ∀ i,Ω i=0→∃ j,x i j≠0)
    (nx : ∀ i j,dot (Head i) (x j)=0)
    (pol : ∀ i j,dot (V i) (x j)≤0)
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    HasTargetDotEdges k U ∨
    (∃ i,Ω i=0 ∧ ∃ c : Fin d→R,(∀ a,0≤c a) ∧
      x i=(fun j=> -(coordinates V c j)) ∧
      (∃ a,0<c a) ∧
      (∀ a b,c a=0→0<c b→dot (V a) (V b)=0) ∧
      (∀ a,0<c a→∀ j,i≠j→dot (V a) (x j)=0)) := by
  by_cases all : ∀ i,0<Ω i
  · left
    let y := fun i j=>x i j/Ω i
    have defy i : y i=(fun j=>(1/Ω i)*x i j) := by funext j;dsimp [y];grind only
    have yl i j := recovery_limit_when_weight_positive _ _ _ _ (all i) (wL i) (xL i j)
    apply bounded_spanning_regular_any_clique Head HI V VI Vn off U y
    · intro i j;rw [defy j,dot_scale_right_real,nx,AwgnFieldToolkit.mul_zero]
    · intro i j
      rw [defy j,dot_scale_right_real]
      have p := inverse_positive_of_positive _ (all j)
      simpa only [AwgnFieldToolkit.mul_zero] using AwgnFieldToolkit.mul_le_mul_of_nonneg_left (pol i j) (le_of_lt p)
    · intro i j ne
      exact relative_score_tail_limit (rel i j ne) (limit_dot _ _ _ _ (yl i) (yl j))
  · right
    have ex : ∃ i,Ω i=0 := by
      by_cases ex : ∃ i,Ω i=0
      · exact ex
      · exfalso
        apply all
        intro i
        have p := Ω0 i
        have n : Ω i≠0 := fun e=>ex ⟨i,e⟩
        grind only
    obtain ⟨i,oi⟩ := ex
    obtain ⟨c,c0,xe,cross⟩ := ambient_full_polar_negative_cone Head HI V VI Vn off (x i)
      (fun j=>nx j i) (fun j=>pol j i)
    have act : ∃ a,0<c a := by
      by_cases H : ∃ j,0<c j
      · exact H
      · exfalso
        obtain ⟨j,N⟩ := mass i oi
        apply N
        have Z : c=(fun _=>0) := funext fun a=>by
          have Q := c0 a
          have P : ¬ 0<c a := fun z=>H ⟨a,z⟩
          grind only
        rw [xe,Z];unfold coordinates
        simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
        grind only
    refine ⟨i,oi,c,c0,xe,act,cross,fun a ap j ne=>?_⟩
    have le := normalized_relative_pair_score_nonpositive _ (fun t=>P t i) (fun t=>P t j)
      (fun t=>w t i) (fun t=>w t j) K (Ω i) (Ω j) (x i) (x j) (rel _ _ ne)
      (fun t=>w0 t i) (fun t=>w0 t j) (wL i) (wL j) (by rw [oi,AwgnFieldToolkit.zero_mul]) (xL i) (xL j)
    let b := fun u=>c u*(-dot (V u) (x j))
    have b0 u : 0≤b u := mul_nonneg (c0 u) (by have H:=pol u j;grind only)
    have S : dot (x i) (x j)=finSum b := by
      rw [xe,show (fun j=> -(coordinates V c j))=(fun j=>(-1:R)*coordinates V c j) by funext j;grind only,
        dot_scale_left_real,dot_comm (coordinates V c) (x j),AwgnFieldProjection.dot_coordinates,←AwgnFieldProjection.finSum_scale]
      congr 1;funext u;rw [dot_comm (x j)];dsimp [b];grind only
    have B := finite_sum_entry_le b b0 a
    rw [←S] at B
    have Z : b a=0 := by have T:=b0 a;grind only
    change c a*(-dot (V a) (x j))=0 at Z
    have D := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c a≠0 by grind only)
    have J := congrArg (fun x:R=>x*(1/c a)) Z
    grind only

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
