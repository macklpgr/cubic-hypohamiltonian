set -eu
mkdir -p data
for i in 10 18 20 22 24 26 28 30 32; do
  curl -fsSL --retry 2 --max-time 25 "https://houseofgraphs.org/data/hypoham/cubic/Hypohamiltonian_graphs_cubic.$i.04.g6" -o data/h$i.g6
  wc -l data/h$i.g6
done
for i in 26 28 30 32; do
  curl -fsSL --retry 2 --max-time 25 "https://houseofgraphs.org/data/almhypoham/cubic/Almost_hypohamiltonian_graphs_cubic.$i.04.g6" -o data/a$i.g6
  wc -l data/a$i.g6
done
