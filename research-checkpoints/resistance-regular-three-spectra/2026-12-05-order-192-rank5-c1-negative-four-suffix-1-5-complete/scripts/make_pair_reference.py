from pathlib import Path
import sys
src,dst=map(Path,sys.argv[1:])
text=src.read_text()
a=' int min_first=argc>4?atoi(argv[4]):-100,max_first=argc>5?atoi(argv[5]):100;'
b='    if(!k){a=max(a,(I)min_first);b=min(b,(I)max_first);}'
assert text.count(a)==text.count(b)==1
text=text.replace(a,a+'\n int min_second=argc>6?atoi(argv[6]):-100,max_second=argc>7?atoi(argv[7]):100;')
text=text.replace(b,b+'\n    if(k==1){a=max(a,(I)min_second);b=min(b,(I)max_second);}')
dst.write_text(text)
