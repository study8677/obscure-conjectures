import CandidatePhysical1155
import ResidualLink1155

namespace Recovery1155
open IntCap AwgnCompletion Lean.Grind A359Topology A359AllOrder
open N1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

noncomputable def physical_labeled_fin1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    {F : PlaneSet} {A B : Nat×Nat} (W : ChartPairCorners1155 P.gen F A B)
    (a b c d : Fin 1155) (ab : a≠b) (cd : c≠d)
    (ma : A=(a.val,b.val)) (mb : B=(c.val,d.val)) :
    PhysicalPair1155 P (P.chord a b ab) (P.chord c d cd) := by
  subst A
  subst B
  exact chartPair_toPhysical1155 P n W

theorem residual_forces_seed1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (S : Covers seedBox (P.gen.scalePow (seedScale:R))) (d e i : Nat)
    (key : (d,e,i)∈allResiduals)
    {F : PlaneSet} (W : ChartPairCorners1155 P.gen F (0,d) (normalizedOther1155 d e i)) :
    (0,d)=(0,22) ∧ normalizedOther1155 d e i=(214,1153) := by
  have grid_impossible (G : GridWitness1155) (ok : G.ok=true)
      {A B : Nat×Nat} (W : ChartPairCorners1155 P.gen F A B)
      (hd : (G.a.val,G.b.val)=A) (he : (G.c.val,G.d'.val)=B) : False := by
    have ab : G.a≠G.b := by
      intro eq
      have l := W.labelA.1
      rw [←hd] at l
      change G.a.val<G.b.val at l
      rw [eq] at l
      omega
    have cd : G.c≠G.d' := by
      intro eq
      have l := W.labelB.1
      rw [←he] at l
      change G.c.val<G.d'.val at l
      rw [eq] at l
      omega
    let U := physical_labeled_fin1155 P n W _ _ _ _ ab cd hd.symm he.symm
    exact checked_grid_exclusion1155 P S G ok ab cd U.E U.ec U.er U.p U.q U.pq U.pE U.qE
      U.distinct U.pA U.pB U.qA U.qB U.ea
  rcases key_has_certificate1155 _ key with seed|⟨G,gkey,gm,ok⟩|⟨G,gkey,gm,ok⟩
  · cases seed
    exact ⟨rfl,seed_links_valid1155⟩
  · cases gkey
    rcases gm with ⟨a,b⟩|⟨a,b⟩
    · exact False.elim (grid_impossible G ok W a b)
    · exact False.elim (grid_impossible G ok W.swap a b)
  · cases gkey
    obtain ⟨a,b,xy⟩ := gm
    have ab : G.a≠G.b := by
      intro eq
      have l := W.labelA.1
      rw [←a] at l
      change G.a.val<G.b.val at l
      rw [eq] at l
      omega
    have cd : G.c≠G.d' := by
      intro eq
      have l := W.labelB.1
      rw [←b] at l
      change G.c.val<G.d'.val at l
      rw [eq] at l
      omega
    let U := physical_labeled_fin1155 P n W _ _ _ _ ab cd a.symm b.symm
    exact False.elim (checked_third_exclusion1155 P S G ab cd xy ok U.E U.ec U.er U.p U.q U.pq U.pE U.qE
      U.distinct U.pA U.pB U.qA U.qB U.ea)

#print axioms residual_forces_seed1155
end Recovery1155
