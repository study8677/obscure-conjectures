import AWGNCompactRankOneFamilyRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_pos le_of_lt)

set_option maxHeartbeats 3000000 in
theorem compact_negative_ray_routes {a : Type} {d : Nat}
    (U P : Nat→a→Fin d→R) (K : R) (w : Nat→a→R) (W c : a→R)
    (x : Fin d→R) (xp : 0<dot x x)
    (wp : ∀ t i,0<w t i) (W0 : ∀ i,0≤W i) (c0 : ∀ i,c i≤0)
    (Wz : ∀ i,W i=0→c i≠0)
    (wL : ∀ i,RealConverges (fun t=>w t i) (W i))
    (PL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (c i*x j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    ((∀ i,0<W i) ∧ ∀ i j,i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    (∃ b,W b=0 ∧ c b<0 ∧ (∀ i,i≠b→0<W i ∧ c i=0)) := by
  rcases compact_rank_one_family_routes U P K w W c x xp wp W0 Wz wL PL rel with ⟨p,h⟩|⟨b,bz,rest,_⟩|⟨i,j,_,_,_,bad,_⟩
  · left
    refine ⟨p,fun i j ne=>⟨_,?_,h i j ne⟩⟩
    have ci := AwgnFieldToolkit.mul_nonneg (show 0≤ -c i by have H:=c0 i;grind only)
      (le_of_lt (inverse_positive_of_positive _ (p i)))
    have cj := AwgnFieldToolkit.mul_nonneg (show 0≤ -c j by have H:=c0 j;grind only)
      (le_of_lt (inverse_positive_of_positive _ (p j)))
    have E : 0≤ -(c i/W i) := by grind only
    have F : 0≤ -(c j/W j) := by grind only
    have L := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (le_of_lt xp) E) F
    grind only
  · right
    have bc : c b<0 := by have H:=Wz b bz;have V:=c0 b;grind only
    refine ⟨b,bz,bc,fun i ne=>⟨rest i ne,?_⟩⟩
    have H := normalized_relative_pair_score_nonpositive (fun t=>dot (U t b) (U t i))
      (fun t=>P t b) (fun t=>P t i) (fun t=>w t b) (fun t=>w t i) K (W b) (W i)
      (fun l=>c b*x l) (fun l=>c i*x l) (rel b i (Ne.symm ne))
      (fun t=>le_of_lt (wp t b)) (fun t=>le_of_lt (wp t i)) (wL b) (wL i)
      (by rw [bz,AwgnFieldToolkit.zero_mul]) (PL b) (PL i)
    rw [line_dot_product] at H
    by_cases Z : c i=0
    · exact Z
    · have cn : 0< -c i := by have J:=c0 i;grind only
      have D := mul_pos (mul_pos xp (show 0< -c b by grind only)) cn
      grind only
  · have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -c i by have H:=c0 i;grind only)
      (show 0≤ -c j by have H:=c0 j;grind only)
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
