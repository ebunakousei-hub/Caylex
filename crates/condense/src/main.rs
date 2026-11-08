#![allow(clippy::needless_borrow)]

use std::path::PathBuf;

use anyhow::Result;
use clap::{Args, Parser, Subcommand};
use condense::native_engine::scan_induced_copies;
use condense::realization::{analyze, check};

#[derive(Debug, Parser)]
#[command(name = "condense", version, about = "Graph realization theory CLI")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Analyze or check a finite graph realization.
    Realize {
        #[command(subcommand)]
        command: RealizeCommand,
    },
    /// Show which supported realization backend is available.
    Backend,
    /// Native Rust port of drlib (no GAP, no external solver): analysis, types, scans, orbit-presheaf profiles.
    Dr {
        #[command(subcommand)]
        command: condense::dr::cli::DrCommand,
    },
}

#[derive(Debug, Subcommand)]
enum RealizeCommand {
    /// Enumerate induced copies and vertex coverage using the native Rust engine.
    Copies(CopyArgs),
    /// List exact R1+ types for the selected probe found in a host graph.
    Analyze(AnalyzeArgs),
    /// Check whether a host graph realizes the type in a JSON specification.
    Check(CheckArgs),
}

#[derive(Debug, Args)]
struct CopyArgs {
    /// Probe graph in graph6 format.
    #[arg(long)]
    probe: String,
    /// Host graph in graph6 format.
    #[arg(long)]
    host: String,
    /// Maximum number of host vertex subsets to examine.
    #[arg(long, default_value_t = 5_000_000)]
    max_subsets: u128,
}

#[derive(Debug, Args)]
struct AnalyzeArgs {
    /// Probe graph in graph6 format.
    #[arg(long)]
    probe: String,
    /// Host graph in graph6 format.
    #[arg(long)]
    host: String,
    /// Path to drlib's drscan executable; defaults to CONDENSE_DRSCAN or PATH.
    #[arg(long)]
    backend: Option<PathBuf>,
    /// Maximum number of copies per probe class passed to drscan.
    #[arg(long, default_value_t = 2_000_000)]
    max_copies: usize,
}

#[derive(Debug, Args)]
struct CheckArgs {
    /// JSON file containing the probe, subgroup generators, and fusion partition.
    #[arg(long)]
    spec: PathBuf,
    /// Host graph in graph6 format.
    #[arg(long)]
    host: String,
    /// Path to drlib's drscan executable; defaults to CONDENSE_DRSCAN or PATH.
    #[arg(long)]
    backend: Option<PathBuf>,
    /// Maximum number of copies per probe class passed to drscan.
    #[arg(long, default_value_t = 2_000_000)]
    max_copies: usize,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Command::Dr { command } => condense::dr::cli::run(command)?,
        Command::Backend => {
            let path = condense::realization::find_backend(None)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "name": "drlib drscan",
                    "path": path,
                    "supported_realization_class": "R1+",
                    "probe_vertices": "2..=7",
                    "host_vertices": "probe size..=64",
                    "note": "The backend uses nauty for automorphism groups."
                }))?
            );
        }
        Command::Realize { command } => match command {
            RealizeCommand::Copies(args) => {
                let result = scan_induced_copies(&args.probe, &args.host, args.max_subsets)?;
                print_json(&result)?;
            }
            RealizeCommand::Analyze(args) => {
                let result = analyze(
                    &args.probe,
                    &args.host,
                    args.backend.as_deref(),
                    args.max_copies,
                )?;
                print_json(&result)?;
            }
            RealizeCommand::Check(args) => {
                let spec = condense::realization::TypeSpec::from_file(&args.spec)?;
                let result = check(&spec, &args.host, args.backend.as_deref(), args.max_copies)?;
                print_json(&result)?;
            }
        },
    }
    Ok(())
}

fn print_json<T: serde::Serialize>(result: &T) -> Result<()> {
    println!("{}", serde_json::to_string_pretty(result)?);
    Ok(())
}
