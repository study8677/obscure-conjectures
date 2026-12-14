import Block1155TreePiece0_18
import Block1155TreePiece18_36
import Block1155TreePiece36_54
import Block1155TreePiece54_72
import Block1155TreePiece72_90
import Block1155TreePiece90_108
import Block1155TreePiece108_126
import Block1155TreePiece126_144
import Block1155TreePiece144_162
import Block1155TreePiece162_180
import Block1155TreePiece180_198
import Block1155TreePiece198_216
import Block1155TreePiece216_234
import Block1155TreePiece234_252
import Block1155TreePiece252_270
import Block1155TreePiece270_288
import Block1155TreePiece288_306
import Block1155TreePiece306_324
import Block1155TreePiece324_342
import Block1155TreePiece342_360
import Block1155TreePiece360_378
import Block1155TreePiece378_396
import Block1155TreePiece396_414
import Block1155TreePiece414_432
import Block1155TreePiece432_450
import Block1155TreePiece450_468
import Block1155TreePiece468_486
import Block1155TreePiece486_504
import Block1155TreePiece504_522
import Block1155TreePiece522_540
import Block1155TreePiece540_558
import Block1155TreePiece558_577
import Block1155TreePiece577_595
import Block1155TreePiece595_613
import Block1155TreePiece613_631
import Block1155TreePiece631_649
import Block1155TreePiece649_667
import Block1155TreePiece667_685
import Block1155TreePiece685_703
import Block1155TreePiece703_721
import Block1155TreePiece721_739
import Block1155TreePiece739_757
import Block1155TreePiece757_775
import Block1155TreePiece775_793
import Block1155TreePiece793_811
import Block1155TreePiece811_829
import Block1155TreePiece829_847
import Block1155TreePiece847_866
import Block1155TreePiece866_884
import Block1155TreePiece884_902
import Block1155TreePiece902_920
import Block1155TreePiece920_938
import Block1155TreePiece938_956
import Block1155TreePiece956_974
import Block1155TreePiece974_992
import Block1155TreePiece992_1010
import Block1155TreePiece1010_1028
import Block1155TreePiece1028_1046
import Block1155TreePiece1046_1064
import Block1155TreePiece1064_1082
import Block1155TreePiece1082_1100
import Block1155TreePiece1100_1118
import Block1155TreePiece1118_1136
import Block1155TreePiece1136_1155
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem valid0_36 : phaseNode1155_0_36.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_0_18.box phaseNode1155_0_36.box &&
    phaseBoxWithin phaseNode1155_18_36.box phaseNode1155_0_36.box) &&
    (phaseNode1155_0_18.valid _ && phaseNode1155_18_36.valid _)) = true
  rw [valid0_18,valid18_36]
  decide +kernel

theorem leaves0_36 : phaseNode1155_0_36.leaves=List.range' 0 36 := by
  change phaseNode1155_0_18.leaves ++ phaseNode1155_18_36.leaves = List.range' 0 36
  rw [leaves0_18,leaves18_36]
  exact List.range'_append_1 (s := 0) (m := 18) (n := 18)

theorem valid36_72 : phaseNode1155_36_72.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_36_54.box phaseNode1155_36_72.box &&
    phaseBoxWithin phaseNode1155_54_72.box phaseNode1155_36_72.box) &&
    (phaseNode1155_36_54.valid _ && phaseNode1155_54_72.valid _)) = true
  rw [valid36_54,valid54_72]
  decide +kernel

theorem leaves36_72 : phaseNode1155_36_72.leaves=List.range' 36 36 := by
  change phaseNode1155_36_54.leaves ++ phaseNode1155_54_72.leaves = List.range' 36 36
  rw [leaves36_54,leaves54_72]
  exact List.range'_append_1 (s := 36) (m := 18) (n := 18)

theorem valid0_72 : phaseNode1155_0_72.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_0_36.box phaseNode1155_0_72.box &&
    phaseBoxWithin phaseNode1155_36_72.box phaseNode1155_0_72.box) &&
    (phaseNode1155_0_36.valid _ && phaseNode1155_36_72.valid _)) = true
  rw [valid0_36,valid36_72]
  decide +kernel

theorem leaves0_72 : phaseNode1155_0_72.leaves=List.range' 0 72 := by
  change phaseNode1155_0_36.leaves ++ phaseNode1155_36_72.leaves = List.range' 0 72
  rw [leaves0_36,leaves36_72]
  exact List.range'_append_1 (s := 0) (m := 36) (n := 36)

theorem valid72_108 : phaseNode1155_72_108.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_72_90.box phaseNode1155_72_108.box &&
    phaseBoxWithin phaseNode1155_90_108.box phaseNode1155_72_108.box) &&
    (phaseNode1155_72_90.valid _ && phaseNode1155_90_108.valid _)) = true
  rw [valid72_90,valid90_108]
  decide +kernel

theorem leaves72_108 : phaseNode1155_72_108.leaves=List.range' 72 36 := by
  change phaseNode1155_72_90.leaves ++ phaseNode1155_90_108.leaves = List.range' 72 36
  rw [leaves72_90,leaves90_108]
  exact List.range'_append_1 (s := 72) (m := 18) (n := 18)

theorem valid108_144 : phaseNode1155_108_144.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_108_126.box phaseNode1155_108_144.box &&
    phaseBoxWithin phaseNode1155_126_144.box phaseNode1155_108_144.box) &&
    (phaseNode1155_108_126.valid _ && phaseNode1155_126_144.valid _)) = true
  rw [valid108_126,valid126_144]
  decide +kernel

theorem leaves108_144 : phaseNode1155_108_144.leaves=List.range' 108 36 := by
  change phaseNode1155_108_126.leaves ++ phaseNode1155_126_144.leaves = List.range' 108 36
  rw [leaves108_126,leaves126_144]
  exact List.range'_append_1 (s := 108) (m := 18) (n := 18)

theorem valid72_144 : phaseNode1155_72_144.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_72_108.box phaseNode1155_72_144.box &&
    phaseBoxWithin phaseNode1155_108_144.box phaseNode1155_72_144.box) &&
    (phaseNode1155_72_108.valid _ && phaseNode1155_108_144.valid _)) = true
  rw [valid72_108,valid108_144]
  decide +kernel

theorem leaves72_144 : phaseNode1155_72_144.leaves=List.range' 72 72 := by
  change phaseNode1155_72_108.leaves ++ phaseNode1155_108_144.leaves = List.range' 72 72
  rw [leaves72_108,leaves108_144]
  exact List.range'_append_1 (s := 72) (m := 36) (n := 36)

theorem valid0_144 : phaseNode1155_0_144.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_0_72.box phaseNode1155_0_144.box &&
    phaseBoxWithin phaseNode1155_72_144.box phaseNode1155_0_144.box) &&
    (phaseNode1155_0_72.valid _ && phaseNode1155_72_144.valid _)) = true
  rw [valid0_72,valid72_144]
  decide +kernel

theorem leaves0_144 : phaseNode1155_0_144.leaves=List.range' 0 144 := by
  change phaseNode1155_0_72.leaves ++ phaseNode1155_72_144.leaves = List.range' 0 144
  rw [leaves0_72,leaves72_144]
  exact List.range'_append_1 (s := 0) (m := 72) (n := 72)

theorem valid144_180 : phaseNode1155_144_180.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_144_162.box phaseNode1155_144_180.box &&
    phaseBoxWithin phaseNode1155_162_180.box phaseNode1155_144_180.box) &&
    (phaseNode1155_144_162.valid _ && phaseNode1155_162_180.valid _)) = true
  rw [valid144_162,valid162_180]
  decide +kernel

theorem leaves144_180 : phaseNode1155_144_180.leaves=List.range' 144 36 := by
  change phaseNode1155_144_162.leaves ++ phaseNode1155_162_180.leaves = List.range' 144 36
  rw [leaves144_162,leaves162_180]
  exact List.range'_append_1 (s := 144) (m := 18) (n := 18)

theorem valid180_216 : phaseNode1155_180_216.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_180_198.box phaseNode1155_180_216.box &&
    phaseBoxWithin phaseNode1155_198_216.box phaseNode1155_180_216.box) &&
    (phaseNode1155_180_198.valid _ && phaseNode1155_198_216.valid _)) = true
  rw [valid180_198,valid198_216]
  decide +kernel

theorem leaves180_216 : phaseNode1155_180_216.leaves=List.range' 180 36 := by
  change phaseNode1155_180_198.leaves ++ phaseNode1155_198_216.leaves = List.range' 180 36
  rw [leaves180_198,leaves198_216]
  exact List.range'_append_1 (s := 180) (m := 18) (n := 18)

theorem valid144_216 : phaseNode1155_144_216.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_144_180.box phaseNode1155_144_216.box &&
    phaseBoxWithin phaseNode1155_180_216.box phaseNode1155_144_216.box) &&
    (phaseNode1155_144_180.valid _ && phaseNode1155_180_216.valid _)) = true
  rw [valid144_180,valid180_216]
  decide +kernel

theorem leaves144_216 : phaseNode1155_144_216.leaves=List.range' 144 72 := by
  change phaseNode1155_144_180.leaves ++ phaseNode1155_180_216.leaves = List.range' 144 72
  rw [leaves144_180,leaves180_216]
  exact List.range'_append_1 (s := 144) (m := 36) (n := 36)

theorem valid216_252 : phaseNode1155_216_252.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_216_234.box phaseNode1155_216_252.box &&
    phaseBoxWithin phaseNode1155_234_252.box phaseNode1155_216_252.box) &&
    (phaseNode1155_216_234.valid _ && phaseNode1155_234_252.valid _)) = true
  rw [valid216_234,valid234_252]
  decide +kernel

theorem leaves216_252 : phaseNode1155_216_252.leaves=List.range' 216 36 := by
  change phaseNode1155_216_234.leaves ++ phaseNode1155_234_252.leaves = List.range' 216 36
  rw [leaves216_234,leaves234_252]
  exact List.range'_append_1 (s := 216) (m := 18) (n := 18)

theorem valid252_288 : phaseNode1155_252_288.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_252_270.box phaseNode1155_252_288.box &&
    phaseBoxWithin phaseNode1155_270_288.box phaseNode1155_252_288.box) &&
    (phaseNode1155_252_270.valid _ && phaseNode1155_270_288.valid _)) = true
  rw [valid252_270,valid270_288]
  decide +kernel

theorem leaves252_288 : phaseNode1155_252_288.leaves=List.range' 252 36 := by
  change phaseNode1155_252_270.leaves ++ phaseNode1155_270_288.leaves = List.range' 252 36
  rw [leaves252_270,leaves270_288]
  exact List.range'_append_1 (s := 252) (m := 18) (n := 18)

theorem valid216_288 : phaseNode1155_216_288.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_216_252.box phaseNode1155_216_288.box &&
    phaseBoxWithin phaseNode1155_252_288.box phaseNode1155_216_288.box) &&
    (phaseNode1155_216_252.valid _ && phaseNode1155_252_288.valid _)) = true
  rw [valid216_252,valid252_288]
  decide +kernel

theorem leaves216_288 : phaseNode1155_216_288.leaves=List.range' 216 72 := by
  change phaseNode1155_216_252.leaves ++ phaseNode1155_252_288.leaves = List.range' 216 72
  rw [leaves216_252,leaves252_288]
  exact List.range'_append_1 (s := 216) (m := 36) (n := 36)

theorem valid144_288 : phaseNode1155_144_288.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_144_216.box phaseNode1155_144_288.box &&
    phaseBoxWithin phaseNode1155_216_288.box phaseNode1155_144_288.box) &&
    (phaseNode1155_144_216.valid _ && phaseNode1155_216_288.valid _)) = true
  rw [valid144_216,valid216_288]
  decide +kernel

theorem leaves144_288 : phaseNode1155_144_288.leaves=List.range' 144 144 := by
  change phaseNode1155_144_216.leaves ++ phaseNode1155_216_288.leaves = List.range' 144 144
  rw [leaves144_216,leaves216_288]
  exact List.range'_append_1 (s := 144) (m := 72) (n := 72)

theorem valid0_288 : phaseNode1155_0_288.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_0_144.box phaseNode1155_0_288.box &&
    phaseBoxWithin phaseNode1155_144_288.box phaseNode1155_0_288.box) &&
    (phaseNode1155_0_144.valid _ && phaseNode1155_144_288.valid _)) = true
  rw [valid0_144,valid144_288]
  decide +kernel

theorem leaves0_288 : phaseNode1155_0_288.leaves=List.range' 0 288 := by
  change phaseNode1155_0_144.leaves ++ phaseNode1155_144_288.leaves = List.range' 0 288
  rw [leaves0_144,leaves144_288]
  exact List.range'_append_1 (s := 0) (m := 144) (n := 144)

theorem valid288_324 : phaseNode1155_288_324.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_288_306.box phaseNode1155_288_324.box &&
    phaseBoxWithin phaseNode1155_306_324.box phaseNode1155_288_324.box) &&
    (phaseNode1155_288_306.valid _ && phaseNode1155_306_324.valid _)) = true
  rw [valid288_306,valid306_324]
  decide +kernel

theorem leaves288_324 : phaseNode1155_288_324.leaves=List.range' 288 36 := by
  change phaseNode1155_288_306.leaves ++ phaseNode1155_306_324.leaves = List.range' 288 36
  rw [leaves288_306,leaves306_324]
  exact List.range'_append_1 (s := 288) (m := 18) (n := 18)

theorem valid324_360 : phaseNode1155_324_360.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_324_342.box phaseNode1155_324_360.box &&
    phaseBoxWithin phaseNode1155_342_360.box phaseNode1155_324_360.box) &&
    (phaseNode1155_324_342.valid _ && phaseNode1155_342_360.valid _)) = true
  rw [valid324_342,valid342_360]
  decide +kernel

theorem leaves324_360 : phaseNode1155_324_360.leaves=List.range' 324 36 := by
  change phaseNode1155_324_342.leaves ++ phaseNode1155_342_360.leaves = List.range' 324 36
  rw [leaves324_342,leaves342_360]
  exact List.range'_append_1 (s := 324) (m := 18) (n := 18)

theorem valid288_360 : phaseNode1155_288_360.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_288_324.box phaseNode1155_288_360.box &&
    phaseBoxWithin phaseNode1155_324_360.box phaseNode1155_288_360.box) &&
    (phaseNode1155_288_324.valid _ && phaseNode1155_324_360.valid _)) = true
  rw [valid288_324,valid324_360]
  decide +kernel

theorem leaves288_360 : phaseNode1155_288_360.leaves=List.range' 288 72 := by
  change phaseNode1155_288_324.leaves ++ phaseNode1155_324_360.leaves = List.range' 288 72
  rw [leaves288_324,leaves324_360]
  exact List.range'_append_1 (s := 288) (m := 36) (n := 36)

theorem valid360_396 : phaseNode1155_360_396.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_360_378.box phaseNode1155_360_396.box &&
    phaseBoxWithin phaseNode1155_378_396.box phaseNode1155_360_396.box) &&
    (phaseNode1155_360_378.valid _ && phaseNode1155_378_396.valid _)) = true
  rw [valid360_378,valid378_396]
  decide +kernel

theorem leaves360_396 : phaseNode1155_360_396.leaves=List.range' 360 36 := by
  change phaseNode1155_360_378.leaves ++ phaseNode1155_378_396.leaves = List.range' 360 36
  rw [leaves360_378,leaves378_396]
  exact List.range'_append_1 (s := 360) (m := 18) (n := 18)

theorem valid396_432 : phaseNode1155_396_432.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_396_414.box phaseNode1155_396_432.box &&
    phaseBoxWithin phaseNode1155_414_432.box phaseNode1155_396_432.box) &&
    (phaseNode1155_396_414.valid _ && phaseNode1155_414_432.valid _)) = true
  rw [valid396_414,valid414_432]
  decide +kernel

theorem leaves396_432 : phaseNode1155_396_432.leaves=List.range' 396 36 := by
  change phaseNode1155_396_414.leaves ++ phaseNode1155_414_432.leaves = List.range' 396 36
  rw [leaves396_414,leaves414_432]
  exact List.range'_append_1 (s := 396) (m := 18) (n := 18)

theorem valid360_432 : phaseNode1155_360_432.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_360_396.box phaseNode1155_360_432.box &&
    phaseBoxWithin phaseNode1155_396_432.box phaseNode1155_360_432.box) &&
    (phaseNode1155_360_396.valid _ && phaseNode1155_396_432.valid _)) = true
  rw [valid360_396,valid396_432]
  decide +kernel

theorem leaves360_432 : phaseNode1155_360_432.leaves=List.range' 360 72 := by
  change phaseNode1155_360_396.leaves ++ phaseNode1155_396_432.leaves = List.range' 360 72
  rw [leaves360_396,leaves396_432]
  exact List.range'_append_1 (s := 360) (m := 36) (n := 36)

theorem valid288_432 : phaseNode1155_288_432.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_288_360.box phaseNode1155_288_432.box &&
    phaseBoxWithin phaseNode1155_360_432.box phaseNode1155_288_432.box) &&
    (phaseNode1155_288_360.valid _ && phaseNode1155_360_432.valid _)) = true
  rw [valid288_360,valid360_432]
  decide +kernel

theorem leaves288_432 : phaseNode1155_288_432.leaves=List.range' 288 144 := by
  change phaseNode1155_288_360.leaves ++ phaseNode1155_360_432.leaves = List.range' 288 144
  rw [leaves288_360,leaves360_432]
  exact List.range'_append_1 (s := 288) (m := 72) (n := 72)

theorem valid432_468 : phaseNode1155_432_468.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_432_450.box phaseNode1155_432_468.box &&
    phaseBoxWithin phaseNode1155_450_468.box phaseNode1155_432_468.box) &&
    (phaseNode1155_432_450.valid _ && phaseNode1155_450_468.valid _)) = true
  rw [valid432_450,valid450_468]
  decide +kernel

theorem leaves432_468 : phaseNode1155_432_468.leaves=List.range' 432 36 := by
  change phaseNode1155_432_450.leaves ++ phaseNode1155_450_468.leaves = List.range' 432 36
  rw [leaves432_450,leaves450_468]
  exact List.range'_append_1 (s := 432) (m := 18) (n := 18)

theorem valid468_504 : phaseNode1155_468_504.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_468_486.box phaseNode1155_468_504.box &&
    phaseBoxWithin phaseNode1155_486_504.box phaseNode1155_468_504.box) &&
    (phaseNode1155_468_486.valid _ && phaseNode1155_486_504.valid _)) = true
  rw [valid468_486,valid486_504]
  decide +kernel

theorem leaves468_504 : phaseNode1155_468_504.leaves=List.range' 468 36 := by
  change phaseNode1155_468_486.leaves ++ phaseNode1155_486_504.leaves = List.range' 468 36
  rw [leaves468_486,leaves486_504]
  exact List.range'_append_1 (s := 468) (m := 18) (n := 18)

theorem valid432_504 : phaseNode1155_432_504.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_432_468.box phaseNode1155_432_504.box &&
    phaseBoxWithin phaseNode1155_468_504.box phaseNode1155_432_504.box) &&
    (phaseNode1155_432_468.valid _ && phaseNode1155_468_504.valid _)) = true
  rw [valid432_468,valid468_504]
  decide +kernel

theorem leaves432_504 : phaseNode1155_432_504.leaves=List.range' 432 72 := by
  change phaseNode1155_432_468.leaves ++ phaseNode1155_468_504.leaves = List.range' 432 72
  rw [leaves432_468,leaves468_504]
  exact List.range'_append_1 (s := 432) (m := 36) (n := 36)

theorem valid504_540 : phaseNode1155_504_540.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_504_522.box phaseNode1155_504_540.box &&
    phaseBoxWithin phaseNode1155_522_540.box phaseNode1155_504_540.box) &&
    (phaseNode1155_504_522.valid _ && phaseNode1155_522_540.valid _)) = true
  rw [valid504_522,valid522_540]
  decide +kernel

theorem leaves504_540 : phaseNode1155_504_540.leaves=List.range' 504 36 := by
  change phaseNode1155_504_522.leaves ++ phaseNode1155_522_540.leaves = List.range' 504 36
  rw [leaves504_522,leaves522_540]
  exact List.range'_append_1 (s := 504) (m := 18) (n := 18)

theorem valid540_577 : phaseNode1155_540_577.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_540_558.box phaseNode1155_540_577.box &&
    phaseBoxWithin phaseNode1155_558_577.box phaseNode1155_540_577.box) &&
    (phaseNode1155_540_558.valid _ && phaseNode1155_558_577.valid _)) = true
  rw [valid540_558,valid558_577]
  decide +kernel

theorem leaves540_577 : phaseNode1155_540_577.leaves=List.range' 540 37 := by
  change phaseNode1155_540_558.leaves ++ phaseNode1155_558_577.leaves = List.range' 540 37
  rw [leaves540_558,leaves558_577]
  exact List.range'_append_1 (s := 540) (m := 18) (n := 19)

theorem valid504_577 : phaseNode1155_504_577.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_504_540.box phaseNode1155_504_577.box &&
    phaseBoxWithin phaseNode1155_540_577.box phaseNode1155_504_577.box) &&
    (phaseNode1155_504_540.valid _ && phaseNode1155_540_577.valid _)) = true
  rw [valid504_540,valid540_577]
  decide +kernel

theorem leaves504_577 : phaseNode1155_504_577.leaves=List.range' 504 73 := by
  change phaseNode1155_504_540.leaves ++ phaseNode1155_540_577.leaves = List.range' 504 73
  rw [leaves504_540,leaves540_577]
  exact List.range'_append_1 (s := 504) (m := 36) (n := 37)

theorem valid432_577 : phaseNode1155_432_577.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_432_504.box phaseNode1155_432_577.box &&
    phaseBoxWithin phaseNode1155_504_577.box phaseNode1155_432_577.box) &&
    (phaseNode1155_432_504.valid _ && phaseNode1155_504_577.valid _)) = true
  rw [valid432_504,valid504_577]
  decide +kernel

theorem leaves432_577 : phaseNode1155_432_577.leaves=List.range' 432 145 := by
  change phaseNode1155_432_504.leaves ++ phaseNode1155_504_577.leaves = List.range' 432 145
  rw [leaves432_504,leaves504_577]
  exact List.range'_append_1 (s := 432) (m := 72) (n := 73)

theorem valid288_577 : phaseNode1155_288_577.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_288_432.box phaseNode1155_288_577.box &&
    phaseBoxWithin phaseNode1155_432_577.box phaseNode1155_288_577.box) &&
    (phaseNode1155_288_432.valid _ && phaseNode1155_432_577.valid _)) = true
  rw [valid288_432,valid432_577]
  decide +kernel

theorem leaves288_577 : phaseNode1155_288_577.leaves=List.range' 288 289 := by
  change phaseNode1155_288_432.leaves ++ phaseNode1155_432_577.leaves = List.range' 288 289
  rw [leaves288_432,leaves432_577]
  exact List.range'_append_1 (s := 288) (m := 144) (n := 145)

theorem valid0_577 : phaseNode1155_0_577.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_0_288.box phaseNode1155_0_577.box &&
    phaseBoxWithin phaseNode1155_288_577.box phaseNode1155_0_577.box) &&
    (phaseNode1155_0_288.valid _ && phaseNode1155_288_577.valid _)) = true
  rw [valid0_288,valid288_577]
  decide +kernel

theorem leaves0_577 : phaseNode1155_0_577.leaves=List.range' 0 577 := by
  change phaseNode1155_0_288.leaves ++ phaseNode1155_288_577.leaves = List.range' 0 577
  rw [leaves0_288,leaves288_577]
  exact List.range'_append_1 (s := 0) (m := 288) (n := 289)

theorem valid577_613 : phaseNode1155_577_613.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_577_595.box phaseNode1155_577_613.box &&
    phaseBoxWithin phaseNode1155_595_613.box phaseNode1155_577_613.box) &&
    (phaseNode1155_577_595.valid _ && phaseNode1155_595_613.valid _)) = true
  rw [valid577_595,valid595_613]
  decide +kernel

theorem leaves577_613 : phaseNode1155_577_613.leaves=List.range' 577 36 := by
  change phaseNode1155_577_595.leaves ++ phaseNode1155_595_613.leaves = List.range' 577 36
  rw [leaves577_595,leaves595_613]
  exact List.range'_append_1 (s := 577) (m := 18) (n := 18)

theorem valid613_649 : phaseNode1155_613_649.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_613_631.box phaseNode1155_613_649.box &&
    phaseBoxWithin phaseNode1155_631_649.box phaseNode1155_613_649.box) &&
    (phaseNode1155_613_631.valid _ && phaseNode1155_631_649.valid _)) = true
  rw [valid613_631,valid631_649]
  decide +kernel

theorem leaves613_649 : phaseNode1155_613_649.leaves=List.range' 613 36 := by
  change phaseNode1155_613_631.leaves ++ phaseNode1155_631_649.leaves = List.range' 613 36
  rw [leaves613_631,leaves631_649]
  exact List.range'_append_1 (s := 613) (m := 18) (n := 18)

theorem valid577_649 : phaseNode1155_577_649.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_577_613.box phaseNode1155_577_649.box &&
    phaseBoxWithin phaseNode1155_613_649.box phaseNode1155_577_649.box) &&
    (phaseNode1155_577_613.valid _ && phaseNode1155_613_649.valid _)) = true
  rw [valid577_613,valid613_649]
  decide +kernel

theorem leaves577_649 : phaseNode1155_577_649.leaves=List.range' 577 72 := by
  change phaseNode1155_577_613.leaves ++ phaseNode1155_613_649.leaves = List.range' 577 72
  rw [leaves577_613,leaves613_649]
  exact List.range'_append_1 (s := 577) (m := 36) (n := 36)

theorem valid649_685 : phaseNode1155_649_685.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_649_667.box phaseNode1155_649_685.box &&
    phaseBoxWithin phaseNode1155_667_685.box phaseNode1155_649_685.box) &&
    (phaseNode1155_649_667.valid _ && phaseNode1155_667_685.valid _)) = true
  rw [valid649_667,valid667_685]
  decide +kernel

theorem leaves649_685 : phaseNode1155_649_685.leaves=List.range' 649 36 := by
  change phaseNode1155_649_667.leaves ++ phaseNode1155_667_685.leaves = List.range' 649 36
  rw [leaves649_667,leaves667_685]
  exact List.range'_append_1 (s := 649) (m := 18) (n := 18)

theorem valid685_721 : phaseNode1155_685_721.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_685_703.box phaseNode1155_685_721.box &&
    phaseBoxWithin phaseNode1155_703_721.box phaseNode1155_685_721.box) &&
    (phaseNode1155_685_703.valid _ && phaseNode1155_703_721.valid _)) = true
  rw [valid685_703,valid703_721]
  decide +kernel

theorem leaves685_721 : phaseNode1155_685_721.leaves=List.range' 685 36 := by
  change phaseNode1155_685_703.leaves ++ phaseNode1155_703_721.leaves = List.range' 685 36
  rw [leaves685_703,leaves703_721]
  exact List.range'_append_1 (s := 685) (m := 18) (n := 18)

theorem valid649_721 : phaseNode1155_649_721.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_649_685.box phaseNode1155_649_721.box &&
    phaseBoxWithin phaseNode1155_685_721.box phaseNode1155_649_721.box) &&
    (phaseNode1155_649_685.valid _ && phaseNode1155_685_721.valid _)) = true
  rw [valid649_685,valid685_721]
  decide +kernel

theorem leaves649_721 : phaseNode1155_649_721.leaves=List.range' 649 72 := by
  change phaseNode1155_649_685.leaves ++ phaseNode1155_685_721.leaves = List.range' 649 72
  rw [leaves649_685,leaves685_721]
  exact List.range'_append_1 (s := 649) (m := 36) (n := 36)

theorem valid577_721 : phaseNode1155_577_721.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_577_649.box phaseNode1155_577_721.box &&
    phaseBoxWithin phaseNode1155_649_721.box phaseNode1155_577_721.box) &&
    (phaseNode1155_577_649.valid _ && phaseNode1155_649_721.valid _)) = true
  rw [valid577_649,valid649_721]
  decide +kernel

theorem leaves577_721 : phaseNode1155_577_721.leaves=List.range' 577 144 := by
  change phaseNode1155_577_649.leaves ++ phaseNode1155_649_721.leaves = List.range' 577 144
  rw [leaves577_649,leaves649_721]
  exact List.range'_append_1 (s := 577) (m := 72) (n := 72)

theorem valid721_757 : phaseNode1155_721_757.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_721_739.box phaseNode1155_721_757.box &&
    phaseBoxWithin phaseNode1155_739_757.box phaseNode1155_721_757.box) &&
    (phaseNode1155_721_739.valid _ && phaseNode1155_739_757.valid _)) = true
  rw [valid721_739,valid739_757]
  decide +kernel

theorem leaves721_757 : phaseNode1155_721_757.leaves=List.range' 721 36 := by
  change phaseNode1155_721_739.leaves ++ phaseNode1155_739_757.leaves = List.range' 721 36
  rw [leaves721_739,leaves739_757]
  exact List.range'_append_1 (s := 721) (m := 18) (n := 18)

theorem valid757_793 : phaseNode1155_757_793.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_757_775.box phaseNode1155_757_793.box &&
    phaseBoxWithin phaseNode1155_775_793.box phaseNode1155_757_793.box) &&
    (phaseNode1155_757_775.valid _ && phaseNode1155_775_793.valid _)) = true
  rw [valid757_775,valid775_793]
  decide +kernel

theorem leaves757_793 : phaseNode1155_757_793.leaves=List.range' 757 36 := by
  change phaseNode1155_757_775.leaves ++ phaseNode1155_775_793.leaves = List.range' 757 36
  rw [leaves757_775,leaves775_793]
  exact List.range'_append_1 (s := 757) (m := 18) (n := 18)

theorem valid721_793 : phaseNode1155_721_793.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_721_757.box phaseNode1155_721_793.box &&
    phaseBoxWithin phaseNode1155_757_793.box phaseNode1155_721_793.box) &&
    (phaseNode1155_721_757.valid _ && phaseNode1155_757_793.valid _)) = true
  rw [valid721_757,valid757_793]
  decide +kernel

theorem leaves721_793 : phaseNode1155_721_793.leaves=List.range' 721 72 := by
  change phaseNode1155_721_757.leaves ++ phaseNode1155_757_793.leaves = List.range' 721 72
  rw [leaves721_757,leaves757_793]
  exact List.range'_append_1 (s := 721) (m := 36) (n := 36)

theorem valid793_829 : phaseNode1155_793_829.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_793_811.box phaseNode1155_793_829.box &&
    phaseBoxWithin phaseNode1155_811_829.box phaseNode1155_793_829.box) &&
    (phaseNode1155_793_811.valid _ && phaseNode1155_811_829.valid _)) = true
  rw [valid793_811,valid811_829]
  decide +kernel

theorem leaves793_829 : phaseNode1155_793_829.leaves=List.range' 793 36 := by
  change phaseNode1155_793_811.leaves ++ phaseNode1155_811_829.leaves = List.range' 793 36
  rw [leaves793_811,leaves811_829]
  exact List.range'_append_1 (s := 793) (m := 18) (n := 18)

theorem valid829_866 : phaseNode1155_829_866.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_829_847.box phaseNode1155_829_866.box &&
    phaseBoxWithin phaseNode1155_847_866.box phaseNode1155_829_866.box) &&
    (phaseNode1155_829_847.valid _ && phaseNode1155_847_866.valid _)) = true
  rw [valid829_847,valid847_866]
  decide +kernel

theorem leaves829_866 : phaseNode1155_829_866.leaves=List.range' 829 37 := by
  change phaseNode1155_829_847.leaves ++ phaseNode1155_847_866.leaves = List.range' 829 37
  rw [leaves829_847,leaves847_866]
  exact List.range'_append_1 (s := 829) (m := 18) (n := 19)

theorem valid793_866 : phaseNode1155_793_866.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_793_829.box phaseNode1155_793_866.box &&
    phaseBoxWithin phaseNode1155_829_866.box phaseNode1155_793_866.box) &&
    (phaseNode1155_793_829.valid _ && phaseNode1155_829_866.valid _)) = true
  rw [valid793_829,valid829_866]
  decide +kernel

theorem leaves793_866 : phaseNode1155_793_866.leaves=List.range' 793 73 := by
  change phaseNode1155_793_829.leaves ++ phaseNode1155_829_866.leaves = List.range' 793 73
  rw [leaves793_829,leaves829_866]
  exact List.range'_append_1 (s := 793) (m := 36) (n := 37)

theorem valid721_866 : phaseNode1155_721_866.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_721_793.box phaseNode1155_721_866.box &&
    phaseBoxWithin phaseNode1155_793_866.box phaseNode1155_721_866.box) &&
    (phaseNode1155_721_793.valid _ && phaseNode1155_793_866.valid _)) = true
  rw [valid721_793,valid793_866]
  decide +kernel

theorem leaves721_866 : phaseNode1155_721_866.leaves=List.range' 721 145 := by
  change phaseNode1155_721_793.leaves ++ phaseNode1155_793_866.leaves = List.range' 721 145
  rw [leaves721_793,leaves793_866]
  exact List.range'_append_1 (s := 721) (m := 72) (n := 73)

theorem valid577_866 : phaseNode1155_577_866.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_577_721.box phaseNode1155_577_866.box &&
    phaseBoxWithin phaseNode1155_721_866.box phaseNode1155_577_866.box) &&
    (phaseNode1155_577_721.valid _ && phaseNode1155_721_866.valid _)) = true
  rw [valid577_721,valid721_866]
  decide +kernel

theorem leaves577_866 : phaseNode1155_577_866.leaves=List.range' 577 289 := by
  change phaseNode1155_577_721.leaves ++ phaseNode1155_721_866.leaves = List.range' 577 289
  rw [leaves577_721,leaves721_866]
  exact List.range'_append_1 (s := 577) (m := 144) (n := 145)

theorem valid866_902 : phaseNode1155_866_902.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_866_884.box phaseNode1155_866_902.box &&
    phaseBoxWithin phaseNode1155_884_902.box phaseNode1155_866_902.box) &&
    (phaseNode1155_866_884.valid _ && phaseNode1155_884_902.valid _)) = true
  rw [valid866_884,valid884_902]
  decide +kernel

theorem leaves866_902 : phaseNode1155_866_902.leaves=List.range' 866 36 := by
  change phaseNode1155_866_884.leaves ++ phaseNode1155_884_902.leaves = List.range' 866 36
  rw [leaves866_884,leaves884_902]
  exact List.range'_append_1 (s := 866) (m := 18) (n := 18)

theorem valid902_938 : phaseNode1155_902_938.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_902_920.box phaseNode1155_902_938.box &&
    phaseBoxWithin phaseNode1155_920_938.box phaseNode1155_902_938.box) &&
    (phaseNode1155_902_920.valid _ && phaseNode1155_920_938.valid _)) = true
  rw [valid902_920,valid920_938]
  decide +kernel

theorem leaves902_938 : phaseNode1155_902_938.leaves=List.range' 902 36 := by
  change phaseNode1155_902_920.leaves ++ phaseNode1155_920_938.leaves = List.range' 902 36
  rw [leaves902_920,leaves920_938]
  exact List.range'_append_1 (s := 902) (m := 18) (n := 18)

theorem valid866_938 : phaseNode1155_866_938.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_866_902.box phaseNode1155_866_938.box &&
    phaseBoxWithin phaseNode1155_902_938.box phaseNode1155_866_938.box) &&
    (phaseNode1155_866_902.valid _ && phaseNode1155_902_938.valid _)) = true
  rw [valid866_902,valid902_938]
  decide +kernel

theorem leaves866_938 : phaseNode1155_866_938.leaves=List.range' 866 72 := by
  change phaseNode1155_866_902.leaves ++ phaseNode1155_902_938.leaves = List.range' 866 72
  rw [leaves866_902,leaves902_938]
  exact List.range'_append_1 (s := 866) (m := 36) (n := 36)

theorem valid938_974 : phaseNode1155_938_974.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_938_956.box phaseNode1155_938_974.box &&
    phaseBoxWithin phaseNode1155_956_974.box phaseNode1155_938_974.box) &&
    (phaseNode1155_938_956.valid _ && phaseNode1155_956_974.valid _)) = true
  rw [valid938_956,valid956_974]
  decide +kernel

theorem leaves938_974 : phaseNode1155_938_974.leaves=List.range' 938 36 := by
  change phaseNode1155_938_956.leaves ++ phaseNode1155_956_974.leaves = List.range' 938 36
  rw [leaves938_956,leaves956_974]
  exact List.range'_append_1 (s := 938) (m := 18) (n := 18)

theorem valid974_1010 : phaseNode1155_974_1010.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_974_992.box phaseNode1155_974_1010.box &&
    phaseBoxWithin phaseNode1155_992_1010.box phaseNode1155_974_1010.box) &&
    (phaseNode1155_974_992.valid _ && phaseNode1155_992_1010.valid _)) = true
  rw [valid974_992,valid992_1010]
  decide +kernel

theorem leaves974_1010 : phaseNode1155_974_1010.leaves=List.range' 974 36 := by
  change phaseNode1155_974_992.leaves ++ phaseNode1155_992_1010.leaves = List.range' 974 36
  rw [leaves974_992,leaves992_1010]
  exact List.range'_append_1 (s := 974) (m := 18) (n := 18)

theorem valid938_1010 : phaseNode1155_938_1010.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_938_974.box phaseNode1155_938_1010.box &&
    phaseBoxWithin phaseNode1155_974_1010.box phaseNode1155_938_1010.box) &&
    (phaseNode1155_938_974.valid _ && phaseNode1155_974_1010.valid _)) = true
  rw [valid938_974,valid974_1010]
  decide +kernel

theorem leaves938_1010 : phaseNode1155_938_1010.leaves=List.range' 938 72 := by
  change phaseNode1155_938_974.leaves ++ phaseNode1155_974_1010.leaves = List.range' 938 72
  rw [leaves938_974,leaves974_1010]
  exact List.range'_append_1 (s := 938) (m := 36) (n := 36)

theorem valid866_1010 : phaseNode1155_866_1010.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_866_938.box phaseNode1155_866_1010.box &&
    phaseBoxWithin phaseNode1155_938_1010.box phaseNode1155_866_1010.box) &&
    (phaseNode1155_866_938.valid _ && phaseNode1155_938_1010.valid _)) = true
  rw [valid866_938,valid938_1010]
  decide +kernel

theorem leaves866_1010 : phaseNode1155_866_1010.leaves=List.range' 866 144 := by
  change phaseNode1155_866_938.leaves ++ phaseNode1155_938_1010.leaves = List.range' 866 144
  rw [leaves866_938,leaves938_1010]
  exact List.range'_append_1 (s := 866) (m := 72) (n := 72)

theorem valid1010_1046 : phaseNode1155_1010_1046.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1010_1028.box phaseNode1155_1010_1046.box &&
    phaseBoxWithin phaseNode1155_1028_1046.box phaseNode1155_1010_1046.box) &&
    (phaseNode1155_1010_1028.valid _ && phaseNode1155_1028_1046.valid _)) = true
  rw [valid1010_1028,valid1028_1046]
  decide +kernel

theorem leaves1010_1046 : phaseNode1155_1010_1046.leaves=List.range' 1010 36 := by
  change phaseNode1155_1010_1028.leaves ++ phaseNode1155_1028_1046.leaves = List.range' 1010 36
  rw [leaves1010_1028,leaves1028_1046]
  exact List.range'_append_1 (s := 1010) (m := 18) (n := 18)

theorem valid1046_1082 : phaseNode1155_1046_1082.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1046_1064.box phaseNode1155_1046_1082.box &&
    phaseBoxWithin phaseNode1155_1064_1082.box phaseNode1155_1046_1082.box) &&
    (phaseNode1155_1046_1064.valid _ && phaseNode1155_1064_1082.valid _)) = true
  rw [valid1046_1064,valid1064_1082]
  decide +kernel

theorem leaves1046_1082 : phaseNode1155_1046_1082.leaves=List.range' 1046 36 := by
  change phaseNode1155_1046_1064.leaves ++ phaseNode1155_1064_1082.leaves = List.range' 1046 36
  rw [leaves1046_1064,leaves1064_1082]
  exact List.range'_append_1 (s := 1046) (m := 18) (n := 18)

theorem valid1010_1082 : phaseNode1155_1010_1082.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1010_1046.box phaseNode1155_1010_1082.box &&
    phaseBoxWithin phaseNode1155_1046_1082.box phaseNode1155_1010_1082.box) &&
    (phaseNode1155_1010_1046.valid _ && phaseNode1155_1046_1082.valid _)) = true
  rw [valid1010_1046,valid1046_1082]
  decide +kernel

theorem leaves1010_1082 : phaseNode1155_1010_1082.leaves=List.range' 1010 72 := by
  change phaseNode1155_1010_1046.leaves ++ phaseNode1155_1046_1082.leaves = List.range' 1010 72
  rw [leaves1010_1046,leaves1046_1082]
  exact List.range'_append_1 (s := 1010) (m := 36) (n := 36)

theorem valid1082_1118 : phaseNode1155_1082_1118.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1082_1100.box phaseNode1155_1082_1118.box &&
    phaseBoxWithin phaseNode1155_1100_1118.box phaseNode1155_1082_1118.box) &&
    (phaseNode1155_1082_1100.valid _ && phaseNode1155_1100_1118.valid _)) = true
  rw [valid1082_1100,valid1100_1118]
  decide +kernel

theorem leaves1082_1118 : phaseNode1155_1082_1118.leaves=List.range' 1082 36 := by
  change phaseNode1155_1082_1100.leaves ++ phaseNode1155_1100_1118.leaves = List.range' 1082 36
  rw [leaves1082_1100,leaves1100_1118]
  exact List.range'_append_1 (s := 1082) (m := 18) (n := 18)

theorem valid1118_1155 : phaseNode1155_1118_1155.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1118_1136.box phaseNode1155_1118_1155.box &&
    phaseBoxWithin phaseNode1155_1136_1155.box phaseNode1155_1118_1155.box) &&
    (phaseNode1155_1118_1136.valid _ && phaseNode1155_1136_1155.valid _)) = true
  rw [valid1118_1136,valid1136_1155]
  decide +kernel

theorem leaves1118_1155 : phaseNode1155_1118_1155.leaves=List.range' 1118 37 := by
  change phaseNode1155_1118_1136.leaves ++ phaseNode1155_1136_1155.leaves = List.range' 1118 37
  rw [leaves1118_1136,leaves1136_1155]
  exact List.range'_append_1 (s := 1118) (m := 18) (n := 19)

theorem valid1082_1155 : phaseNode1155_1082_1155.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1082_1118.box phaseNode1155_1082_1155.box &&
    phaseBoxWithin phaseNode1155_1118_1155.box phaseNode1155_1082_1155.box) &&
    (phaseNode1155_1082_1118.valid _ && phaseNode1155_1118_1155.valid _)) = true
  rw [valid1082_1118,valid1118_1155]
  decide +kernel

theorem leaves1082_1155 : phaseNode1155_1082_1155.leaves=List.range' 1082 73 := by
  change phaseNode1155_1082_1118.leaves ++ phaseNode1155_1118_1155.leaves = List.range' 1082 73
  rw [leaves1082_1118,leaves1118_1155]
  exact List.range'_append_1 (s := 1082) (m := 36) (n := 37)

theorem valid1010_1155 : phaseNode1155_1010_1155.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_1010_1082.box phaseNode1155_1010_1155.box &&
    phaseBoxWithin phaseNode1155_1082_1155.box phaseNode1155_1010_1155.box) &&
    (phaseNode1155_1010_1082.valid _ && phaseNode1155_1082_1155.valid _)) = true
  rw [valid1010_1082,valid1082_1155]
  decide +kernel

theorem leaves1010_1155 : phaseNode1155_1010_1155.leaves=List.range' 1010 145 := by
  change phaseNode1155_1010_1082.leaves ++ phaseNode1155_1082_1155.leaves = List.range' 1010 145
  rw [leaves1010_1082,leaves1082_1155]
  exact List.range'_append_1 (s := 1010) (m := 72) (n := 73)

theorem valid866_1155 : phaseNode1155_866_1155.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_866_1010.box phaseNode1155_866_1155.box &&
    phaseBoxWithin phaseNode1155_1010_1155.box phaseNode1155_866_1155.box) &&
    (phaseNode1155_866_1010.valid _ && phaseNode1155_1010_1155.valid _)) = true
  rw [valid866_1010,valid1010_1155]
  decide +kernel

theorem leaves866_1155 : phaseNode1155_866_1155.leaves=List.range' 866 289 := by
  change phaseNode1155_866_1010.leaves ++ phaseNode1155_1010_1155.leaves = List.range' 866 289
  rw [leaves866_1010,leaves1010_1155]
  exact List.range'_append_1 (s := 866) (m := 144) (n := 145)

theorem valid577_1155 : phaseNode1155_577_1155.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_577_866.box phaseNode1155_577_1155.box &&
    phaseBoxWithin phaseNode1155_866_1155.box phaseNode1155_577_1155.box) &&
    (phaseNode1155_577_866.valid _ && phaseNode1155_866_1155.valid _)) = true
  rw [valid577_866,valid866_1155]
  decide +kernel

theorem leaves577_1155 : phaseNode1155_577_1155.leaves=List.range' 577 578 := by
  change phaseNode1155_577_866.leaves ++ phaseNode1155_866_1155.leaves = List.range' 577 578
  rw [leaves577_866,leaves866_1155]
  exact List.range'_append_1 (s := 577) (m := 289) (n := 289)

theorem valid0_1155 : phaseNode1155_0_1155.valid (fun j=>rootTable1155[j]!)=true := by
  change ((phaseBoxWithin phaseNode1155_0_577.box phaseNode1155_0_1155.box &&
    phaseBoxWithin phaseNode1155_577_1155.box phaseNode1155_0_1155.box) &&
    (phaseNode1155_0_577.valid _ && phaseNode1155_577_1155.valid _)) = true
  rw [valid0_577,valid577_1155]
  decide +kernel

theorem leaves0_1155 : phaseNode1155_0_1155.leaves=List.range' 0 1155 := by
  change phaseNode1155_0_577.leaves ++ phaseNode1155_577_1155.leaves = List.range' 0 1155
  rw [leaves0_577,leaves577_1155]
  exact List.range'_append_1 (s := 0) (m := 577) (n := 578)

theorem phaseTable1155_valid : phaseTable1155.valid (fun j=>rootTable1155[j]!)=true := valid0_1155
theorem phaseTable1155_leaves : phaseTable1155.leaves=List.range 1155 := leaves0_1155.trans List.range_eq_range'.symm
end A359AllOrder
