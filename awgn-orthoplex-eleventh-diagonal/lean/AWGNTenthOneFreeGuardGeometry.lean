import AWGNTenthBothDivergentPreparedLane
import AWGNPreparedSameRayDivergence

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 11000000 in
theorem TwoPairsThreeRegularDivergentPacket.one_free_guard_geometry {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (both : ∀ r,(P.pk r).weight=0)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (ip : 0<P.b (Fin.castAdd f (0:Fin 2)) i) (jp : 0<P.b (Fin.castAdd f (1:Fin 2)) j)
    (iz : ∀ k,k≠i→P.b (Fin.castAdd f (0:Fin 2)) k=0)
    (jz : ∀ k,k≠j→P.b (Fin.castAdd f (1:Fin 2)) k=0) :
    let G := fun a=>v (L.D a)
    (∀ a b,a≠b→dot (G a) (G b)=0) ∧
    ((P.pk 0).val=(fun t=> -(P.b (Fin.castAdd f (0:Fin 2)) i*G i t))) ∧
    ((P.pk 1).val=(fun t=> -(P.b (Fin.castAdd f (1:Fin 2)) j*G j t))) ∧
    (∀ z,∃ c:R,0≤c ∧ ∀ t,y z t= -(c*G l t)) ∧
    (∀ x : Fin (n+5)→R,
      (∀ k,dot (P.W0 k) x=0)→(∀ k,dot (v (L.A k 0)) x=0)→
      dot (G i) x=0→dot (G j) x=0→dot (G l) x≤0→
      ∃ c:R,0≤c ∧ ∀ t,x t= -(c*G l t)) := by
  intro G
  obtain ⟨rep,pos,dis,yp⟩ := P.both_support_geometry sp both fg fa df
  have offi a (ne : a≠i) : dot (G a) (G i)=0 := P.sep (Fin.castAdd f 0) a i (iz a ne) ip
  have offj a (ne : a≠j) : dot (G a) (G j)=0 := P.sep (Fin.castAdd f 1) a j (jz a ne) jp
  have offf a b (ne : a≠b) : dot (G a) (G b)=0 := by
    rcases three_distinct_guards_cover_indices i j l ij il jl a with k|k|k
    · subst a; rw [dot_comm];exact offi _ (Ne.symm ne)
    · subst a; rw [dot_comm];exact offj _ (Ne.symm ne)
    · subst a
      rcases three_distinct_guards_cover_indices i j l ij il jl b with e|e|e
      · subst b;exact offi _ (Ne.symm il)
      · subst b;exact offj _ (Ne.symm jl)
      · exact False.elim (ne e.symm)
  have repi : (P.pk 0).val=(fun t=> -(P.b (Fin.castAdd f (0:Fin 2)) i*G i t)) := by
    have E := rep 0
    change (P.pk 0).val=(fun t=> -(coordinates G (P.b (Fin.castAdd f 0)) t)) at E
    rwa [three_guard_singleton_coordinates G _ i iz] at E
  have repj : (P.pk 1).val=(fun t=> -(P.b (Fin.castAdd f (1:Fin 2)) j*G j t)) := by
    have E := rep 1
    change (P.pk 1).val=(fun t=> -(coordinates G (P.b (Fin.castAdd f 1)) t)) at E
    rwa [three_guard_singleton_coordinates G _ j jz] at E
  refine ⟨offf,repi,repj,?_,?_⟩
  · intro z
    apply three_guard_two_fixed_perp_is_free_ray G L.dp offf i j l ij il jl (P.b (Fin.natAdd 2 z)) (P.b0 _) (y z)
      (by simpa only [Fin.addCases_right] using P.be (Fin.natAdd 2 z))
      (yp 0 i z ip) (yp 1 j z jp)
  · intro x xW xA xi xj xl
    let Head := joinVectors P.W0 (fun i=>v (L.A i 0))
    have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
    have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
      geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
    have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 L.ee
      (fun i j=>norm _ (L.am j 0) i)
    have HG k a : dot (Head k) (G a)=0 := Fin.addCases (m:=n) (n:=2) (motive:=fun k=>dot (Head k) (G a)=0)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_left] using norm _ (L.dm a) k)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_right] using L.eo k a) k
    have XH k : dot (Head k) x=0 := Fin.addCases (m:=n) (n:=2) (motive:=fun k=>dot (Head k) x=0)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW k)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_right] using xA k) k
    exact three_guard_two_fixed_perp_negative_free_ray Head HI G L.dd HG L.dp offf i j l ij il jl x XH xi xj xl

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
