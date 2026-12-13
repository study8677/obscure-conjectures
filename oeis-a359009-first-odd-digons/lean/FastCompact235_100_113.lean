import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_100_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(214,448),(215,449),(216,450),(217,451),(218,452),(219,453),(220,454),(221,455),(222,456),(223,457)],[(215,449),(216,450),(217,451),(218,452),(219,453),(220,454),(221,455),(222,456)],[(216,450),(217,451),(218,452),(219,453),(220,454),(221,455)],[(217,451),(218,452),(219,453),(220,454)],[(218,452),(219,453)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 100 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_100_113
