set -eu -o pipefail
for i in 24 26 28; do
  case $i in
    24) u=cub24-gir6;;
    *) u=Generated_graphs.$i.06;;
  esac
  curl -fsSL --max-time 120 https://houseofgraphs.org/data/cubics/$u.g6.gz | nice -n 15 gzip -dc | nice -n 15 ./halves /dev/stdin | sed "s@/dev/stdin@$u@g"
done
