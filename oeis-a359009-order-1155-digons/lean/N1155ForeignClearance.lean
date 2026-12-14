import N1155PhysicalBounds
import Block1155TreeValid
import Block1155AllChecks
import AllOrderDigonPolygon

namespace N1155
open A359AllOrder IntCap AwgnCompletion Lean.Grind
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

noncomputable def chordPower (a : Point R) (i j : Nat) (z : Point R) : R :=
  (z.sub ((a.cpow i).add (a.cpow j))).normSq-((a.cpow i).sub (a.cpow j)).normSq

theorem chordPower_symm (a : Point R) (i j : Nat) (z : Point R) :
    chordPower a i j z = chordPower a j i z := by
  simp only [chordPower,Point.add,Point.sub,Point.normSq]
  grind only

theorem chartClear_oriented (a z : Point R)
    (hs : Covers seedBox (a.scalePow (seedScale:R))) (hu : a.normSq=1)
    (hb : Covers physicalCap1155 (z.scalePow (blockScale1155:R)))
    (k d : Nat) (hk : k<1155) (hd : 0<d) (hd' : d≤577)
    (hex : except1155 d k=false) : chordPower a k (k+d) z ≠ 0 := by
  let low (j : Nat) (hj : j<1155) :=
    lowFromHigh (a.cpow j) j hj (rootHighFromSeed a hs j (by omega))
  have hm : k∈phaseTable1155.leaves := phaseTable1155_leaves.symm ▸ List.mem_range.mpr hk
  obtain ⟨box,sgn,cv⟩ := phaseTable1155.classify phaseTable1155_valid
    (fun b=>(phaseBlockPower blockScale1155 physicalCap1155 rootTable1155[0]! rootTable1155[d]! b).strict)
    (except1155 d) (block1155Checked d hd hd') k hm hex (low k hk)
  have neq := phaseBlockPower_not_on_rotated_chord (low 0 (by decide))
    (low d (by omega)) cv hb sgn
  have root1 : turn (a.cpow k) (a.cpow 0) = a.cpow k := by
    rw [← turn_pows,Nat.add_zero]
  have root2 : turn (a.cpow k) (a.cpow d) = a.cpow (k+d) := (turn_pows a k d).symm
  have addDist (w u v : Point R) : turn w (u.add v) = (turn w u).add (turn w v) := by
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.add]
  have subDist (w u v : Point R) : turn w (u.sub v) = (turn w u).sub (turn w v) := by
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.sub]
  have eq := norm_turn_unit (a.cpow k) ((a.cpow 0).sub (a.cpow d)) (cpow_unit a hu k)
  rw [subDist, root1, root2] at eq
  rw [addDist,root1,root2,←eq] at neq
  intro H
  apply neq
  unfold chordPower at H
  grind only

theorem chartClear_sorted (a z : Point R)
    (hs : Covers seedBox (a.scalePow (seedScale:R))) (hu : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (hb : Covers physicalCap1155 (z.scalePow (blockScale1155:R)))
    (i j : Nat) (hij : i<j) (hj : j<1155)
    (h01 : (i,j)≠(0,22)) (h02 : (i,j)≠(214,1153)) :
    chordPower a i j z ≠ 0 := by
  by_cases h : j-i≤577
  · let d := j-i
    have eq : i+d=j := by dsimp [d]; omega
    rw [←eq]
    apply chartClear_oriented a z hs hu hb i d (by omega) (by dsimp [d];omega) h
    apply Bool.eq_false_iff.mpr
    intro H
    rcases _root_.of_decide_eq_true H with ⟨d0,i0⟩|⟨d1,i1⟩
    · apply h01
      apply Prod.ext
      · exact i0
      · change j=22
        omega
    · omega
  · let d := 1155+i-j
    have eq : j+d=i+1155 := by dsimp [d];omega
    have wrap : a.cpow (j+d) = a.cpow i := by rw [eq,turn_pows,ord,turn_one_right]
    have ex : except1155 d j=false := by
      apply Bool.eq_false_iff.mpr
      intro A
      rcases _root_.of_decide_eq_true A with ⟨d0,j0⟩|⟨d1,j1⟩
      · omega
      · apply h02
        apply Prod.ext
        · change i=214
          omega
        · exact j1
    have zz := chartClear_oriented a z hs hu hb j d hj (by dsimp [d];omega)
      (by dsimp [d];omega) ex
    unfold chordPower at zz
    rw [wrap] at zz
    rw [chordPower_symm a i j z]
    exact zz

#print axioms chartClear_sorted
end N1155
