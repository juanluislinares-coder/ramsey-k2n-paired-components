# Usage: awk -f cobertura.awk datos/registro/*.txt datos/U14.txt
# Compare full, repeated and partitioned walks with the stored list.
function fail(s){print "Error: " s " " FILENAME; bad=1; exit 1}
function note(i,v){if(i<0||i>=1198||(i in val && val[i]!=v))fail("case " i);val[i]=v}
FILENAME ~ /U14.txt$/ {actual[$1]++;next}
$1=="línea" {
  if($11!="nodos" || $14!="U")fail("format")
  i=$2+0
  if(/CORTADO/){cut[FILENAME,i]=1;nc[FILENAME]++;next}
  got[FILENAME,i]=$15+0
  cum[FILENAME]+=$15
  next
}
$1=="parte" {
  split($2,x,"/")
  a=x[1]+0;step=x[2]+0
  if($4!=0 || ($5!="ceros<=64:" && $5!="ceros<=60:") || done[FILENAME]++)fail("summary")
  if(step!=60 && step!=1198)fail("step")
  if($9+0!=nc[FILENAME]+0 || $15+0!=cum[FILENAME]+0)fail("totals")
  if(FILENAME ~ /sim_[0-9]+.txt$/){
    if(step!=1198||a!=446||$7+0!=1||$9+0!=0||$15+0!=0)fail("446")
    k=FILENAME;sub(/.*sim_/,"",k);sub(/.txt$/,"",k)
    sim[k+0]++
    next
  }
  cnt=0
  for(i=a;i<1198;i+=step){
    cnt++
    if(!cut[FILENAME,i])note(i,got[FILENAME,i]+0)
  }
  if(cnt!=$7+0)fail("length")
  next
}
{fail("unknown line")}
END {
  if(bad)exit 1
  for(i=0;i<44;i++)if(sim[i]!=1)fail("fragment " i)
  note(446,0)
  for(i=0;i<1198;i++){
    if(!(i in val)||val[i]!=actual[i]+0)fail("missing/mismatch " i)
    total+=val[i];if(val[i]>0)positive++
  }
  if(total!=2660 || positive!=17)fail("tally")
  print "1198/1198 cases accounted for,",positive,"nonempty,",total,"entries"
}
