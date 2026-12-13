import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_61_98
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(165,394),(177,400),(186,412),(192,421),(196,427),(199,431)],[(166,395),(177,401),(186,412),(192,421),(196,427),(198,431)],[(167,396),(178,402),(187,413),(193,422),(197,428)],[(168,397),(179,403),(187,414),(193,422),(196,428)],[(169,398),(180,404),(188,415),(194,423),(195,429)],[(171,399),(182,406),(189,417),(194,424)],[(172,400),(182,407),(189,417),(193,424)],[(173,401),(183,408),(190,418),(192,425)],[(174,402),(183,409),(190,418),(191,425)],[(175,403),(184,410),(190,419)],[(176,404),(185,411),(189,420)],[(177,405),(185,412),(188,420)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 61 98 dataRows=true := by decide +kernel
end A359009.FastCompact235_61_98
